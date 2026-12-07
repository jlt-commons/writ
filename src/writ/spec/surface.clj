(ns writ.spec.surface
  "The spec surface's state and the checks its macros run: the registry
  of specs and proofs, signatures, and the shape of a `graph`."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.arity :as arity]
            [writ.book :as book]
            [writ.lower :as l]
            [writ.prove.term :as pterm]
            [writ.rng :as rng]))

(defn fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

;; test.check's random numbers, the same ones, made without bignums
(rng/install!)

;; --- the spec surface ----------------------------------------------------

(def registry
  "spec ns name -> {:target sym :data [form] :anns {name sig} :laws [law]}"
  (atom {}))

(defn simple-sym? [x] (and (symbol? x) (nil? (namespace x))))

(defn parse-sig
  "`[A B -> R]` into {:params [A B] :ret R}; where names the form."
  [where sig]
  (when-not (vector? sig)
    (fail! where " needs a signature vector like [A B -> R]"))
  (let [[ps [arrow & rs]] (split-with #(not= '-> %) sig)]
    (when-not (and (= '-> arrow) (= 1 (count rs)))
      (fail! where " must end in `-> ReturnType`, had: " (pr-str sig)))
    {:params (vec ps) :ret (first rs)}))

(defn parse-ann
  "`[A B -> R]` into {:params [A B] :ret R}."
  [nm sig]
  (when-not (simple-sym? nm)
    (fail! "`ann` needs a simple fn name, had: `" (pr-str nm) "`"))
  (parse-sig (str "`ann " nm "`") sig))

(def proofs
  "proof ns name -> {:proves spec-ns :lemmas [lemma] :hints {law hint}}"
  (atom {}))

(defn -register-proof! [proof-ns k v]
  (swap! proofs update proof-ns
         (fn [e] (case k
                   :proves {:proves v :lemmas [] :hints {} :decreases-via {}}
                   :lemma (update e :lemmas conj v)
                   :hint (assoc-in e [:hints (first v)] (second v))
                   :decreases-via (let [[f opts] v]
                                    (when (contains? (:decreases-via e) f)
                                      (fail! "duplicate `decreases-via` declaration for `" f "`"))
                                    (assoc-in e [:decreases-via f] opts)))))
  nil)

(defn- ann-key
  "The key an ann of f with n params is kept under in entry e: f, or
  f%n once f has anns of more than one arity."
  [e f n]
  (let [old (get-in e [:anns f])]
    (if (or (and old (= n (count (:params old))))
            (and (nil? old) (not-any? #(= f (first (arity/split-name %))) (keys (:anns e)))))
      f
      (arity/arity-name f n))))

(defn- place-ann
  "Entry e with ann sig of fn f.  A second ann of f with another number
  of params signs another arity: each is then kept as f%n, the ann and
  contract kept as f first moved there."
  [e f sig]
  (let [n (count (:params sig))
        old (get-in e [:anns f])
        e (if (and old (not= n (count (:params old))))
            (let [k (arity/arity-name f (count (:params old)))]
              (cond-> (-> e (update :anns dissoc f) (assoc-in [:anns k] old))
                (contains? (:contracts e) f)
                (-> (update :contracts dissoc f) (assoc-in [:contracts k] (get-in e [:contracts f])))))
            e)]
    (assoc-in e [:anns (ann-key e f n)] sig)))

(defn -register! [spec-ns k v]
  (swap! registry update spec-ns
         (fn [e] (case k
                   :target (merge {:target (first v) :data [] :anns {} :laws [] :calls [] :machines []
                                   :refines [] :graphs []}
                                  (second v))
                   :refine (update e :refines (fnil conj []) v)
                   ;; [R fields]: refinement R is defrecord R's type
                   :record (let [[r fields] v]
                             (-> e
                                 (assoc-in [:records r] fields)
                                 (update :refines (fn [rs] (mapv #(cond-> % (= r (:name %)) (assoc :record true))
                                                                 rs)))))
                   :graph (update e :graphs (fnil conj []) v)
                   :data (update e :data conj v)
                   :calls (update e :calls (fnil conj []) v)
                   :flow (update e :flows (fnil conj []) v)
                   :machine (update e :machines (fnil conj []) v)
                   :invariant (update e :invariants (fnil conj []) v)
                   :loop-spec (update e :loop-specs (fnil conj []) v)
                   :question (update e :questions (fnil conj []) v)
                   :recommends (let [[f opts] v]
                                 (when (contains? (:recommends e) f)
                                   (fail! "duplicate `recommends` declaration for `" f "`"))
                                 (assoc-in e [:recommends f] opts))
                   :assume-fn (assoc-in e [:assumes (first v)] (second v))
                   :assume-law (update e :assumptions (fnil conj []) v)
                   :ann (place-ann e (first v) (second v))
                   ;; [f opts n]: under the key f's ann of n params went to
                   :contract (assoc-in e [:contracts (if (= 3 (count v)) (ann-key e (first v) (nth v 2)) (first v))]
                                       (second v))
                   :law (update e :laws conj v))))
  nil)

(def levels
  "What a law's evidence may be, strongest first.  A law is proved when the
  prover proves it, when it is closed and evaluates to true, or when an
  existential has a witness; tested when it only ran on generated inputs."
  [:proved :tested])

(defn check-level! [where lv]
  (when-not (some #{lv} levels)
    (fail! where ": :require must be :proved or :tested, had: " (pr-str lv))))

(defn contract-fn!
  "Check an ann's :requires or :ensures: (fn [arg ...] test), taking n
  parameters."
  [where k f n what]
  (when-not (and (seq? f) (= 'fn (first f)) (= 3 (count f)) (vector? (second f))
                 (every? simple-sym? (second f)) (= n (count (second f))))
    (fail! where ": " k " takes " what ", as (fn [" (str/join " " (repeat n "x")) "] test), had "
           (pr-str f))))

(defn resolve-callee
  "A callee as the spec writes it: a target fn by its simple name, or a fn
  of another namespace, whose alias in the spec namespace is resolved."
  [g]
  (if-let [n (namespace g)]
    (if-let [a (get (ns-aliases *ns*) (symbol n))]
      (symbol (str (ns-name a)) (name g))
      (l/host-name g))
    g))

(def ^:private graph-keys #{:states :edges :start :never :before :final :tested :witnesses :runs :depth :actors
                             :model})

(declare guard-of)

(declare one-line-helpers)

(defn- when-shape!
  "An edge's :when must be (fn [state arg ...] test), taking the edge fn's
  n arguments."
  [edge w n]
  (when-not (and (seq? w) (= 'fn (first w)) (vector? (second w)) (= 3 (count w)))
    (fail! edge " needs :when (fn [state arg ...] test), or the name of a fn of the spec, of one"
           " expression, that takes the step's arguments in its order; had " (pr-str w)))
  (when-not (= n (count (second w)))
    (fail! edge ": its :when takes the fn's " n " argument(s), in the fn's order, had "
           (pr-str (second w)))))

(defn- by-acting-index
  "The position of the argument of the graph's :actors type among edge
  k's fn's parameters, the state first; fails, naming edge, when :by is
  malformed or no argument can act."
  [edge actors k by]
  (when-not (map? actors)
    (fail! edge ": :by needs the graph's :actors, {:type T :role :key},"
           " to know which argument acts"))
  (when-not (and (set? by) (seq by))
    (fail! edge ": :by is a set of the roles that may take the step, had "
           (pr-str by)))
  (let [args (rest k)
        order (if (some #{'_} args) (vec args) (into ['_] args))
        i (first (keep-indexed #(when (= (:type actors) %2) %1) order))]
    (when-not i
      (fail! edge " takes no " (:type actors) ", so no one is there to act;"
             " give it one, or drop :by"))
    [order i]))

(defn- by-edge-when
  "Edge map tos, from state from keyed k, with its :by made a guard joined
  by `and` with its own :when, kept as :own-when."
  [where actors from k tos]
  (let [edge (str where ": the edge " (pr-str from) " " (pr-str k))
        by (:by tos)
        [order i] (by-acting-index edge actors k by)
        ps (vec (for [j (range (count order))] (symbol (str "by%" j))))
        who (nth ps i)
        test (list 'contains? by (if (:role actors) (list 'get who (:role actors)) who))
        w (:when tos)
        _ (when (contains? tos :when) (when-shape! edge w (count order)))
        ;; the edge's own test, in the joined fn's
        ;; names, its clauses kept as clauses
        own (when w (guard-of w ps))
        body (cond (nil? w) test
                   (and (seq? own) (= 'and (first own))) (concat own [test])
                   :else (list 'and own test))]
    (cond-> (assoc tos :when (list 'fn ps body))
      w (assoc :own-when w))))

(defn- by-edge
  "Edge from state from keyed k, its targets tos, or each of its cases,
  with any :by made a guard."
  [where actors from k tos]
  (cond
    (vector? tos) (mapv #(by-edge where actors from k %) tos)
    (and (map? tos) (contains? tos :by)) (by-edge-when where actors from k tos)
    :else tos))

(defn by->when
  "A graph's edges with each :by, the roles that may take the step, made
  a guard: the step is taken when the acting argument -- the one of the
  graph's :actors type -- has one of the roles, and joined by `and` with
  the edge's own :when.  Anyone else is refused, as by any guard."
  [where {:keys [actors edges] :as m}]
  (assoc m :edges
         (into {} (for [[from es] edges]
                    [from (into {} (for [[k tos] es]
                                     [k (by-edge where actors from k tos)]))]))))

(def projections
  "clojure.core fns an edge may use to take a state out of a tuple state:
  the tuple element's position, from its arity."
  {'first (constantly 0), 'second (constantly 1), 'last dec})

(defn- named-edge-when
  "A :when w of edge k that names a spec fn of the edge fn's arguments, as
  :when may-borrow?, made that fn's own (fn [params] body), so the graph
  and the laws share one guard and its clauses are each seen.  Any
  other w is kept."
  [where k w]
  (let [n (inc (count (remove #{'_} (rest k))))
        [ps body] (get (one-line-helpers (ns-name *ns*)) w)]
    (cond
      (and ps (= n (count ps))) (list 'fn ps body)
      ps (fail! where ": the edge " (pr-str k) " names :when " w ", which takes "
                (count ps) " argument(s); the step's fn takes " n)
      ;; not the spec's: the shape check says what a :when is
      :else w)))

(defn- name-case-when
  "Edge map or case c of edge k with a :when that names a spec fn made
  that fn; c as it is otherwise."
  [where k c]
  (if (and (map? c) (symbol? (:when c)))
    (update c :when #(named-edge-when where k %))
    c))

(defn- name-state-whens
  "The edges e out of one state, each :when that names a spec fn made
  that fn, in an edge map and in each of an edge's cases."
  [where e]
  (into {} (for [[k tos] e]
             [k (if (vector? tos)
                  (mapv #(name-case-when where k %) tos)
                  (name-case-when where k tos))])))

(defn name-edge-whens
  "Graph map m0 with each edge's :when that names a spec fn made that
  fn."
  [where m0]
  (if (and (map? m0) (map? (:edges m0)))
    (update m0 :edges
            (fn [es] (into {} (for [[from e] es]
                                [from (if (map? e) (name-state-whens where e) e)]))))
    m0))

(defn- graph-actors!
  "Fails unless a graph's :actors a, when given, is {:type T :role :key}."
  [where a]
  (when a
    (when-not (and (map? a) (symbol? (:type a)) (every? #{:type :role} (keys a))
                   (or (nil? (:role a)) (keyword? (:role a))))
      (fail! where ": :actors is {:type T :role :key}: the type of the argument that acts, and the key"
             " of it that holds the role (none when the value is the role), had " (pr-str a)))))

(defn- graph-model!
  "Fails unless a graph's :model md, when given, is {:view f :steps {step
  model-step ...}}."
  [where md]
  (when md
    (when-not (and (map? md) (simple-sym? (:view md)) (map? (:steps md))
                   (every? (fn [[k v]] (and (simple-sym? k) (simple-sym? v))) (:steps md))
                   (every? #{:view :steps} (keys md)))
      (fail! where ": :model is {:view f :steps {step model-step ...}}: the spec's fn from a state to"
             " its model, and for each step fn of the graph the spec's fn that does the same to the"
             " model, taking the model and the step's other arguments; had " (pr-str md)))))

(defn graph-shape!
  "Fails unless graph nm's map m has its name, keys, :actors, :model and
  :runs in shape."
  [where nm m]
  (when-not (simple-sym? nm)
    (fail! "a `graph` name must be a simple symbol: `" (pr-str nm) "`"))
  (when-not (and (map? m) (map? (:states m)) (map? (:edges m)))
    (fail! where " needs a map with :states (state -> type) and :edges"))
  (when-let [bad (seq (remove graph-keys (keys m)))]
    (fail! where " has unknown keys: " (pr-str bad) "; it takes " (pr-str (sort graph-keys))))
  (graph-actors! where (:actors m))
  (graph-model! where (:model m))
  (when (and (contains? m :runs) (not (pos-int? (:runs m))))
    (fail! where ": :runs is how many runs to walk from :start, a positive integer, had "
           (pr-str (:runs m)))))

(defn- graph-known!
  "Fails unless s, which what names, is one of the graph's states."
  [where states what s]
  (when-not (contains? states s)
    (fail! where ": " what " names " (pr-str s) ", which is not a state")))

(defn- graph-witnesses!
  "Fails unless a graph's :witnesses w, when given, maps [from to] of
  states to [value arg ...]."
  [where states w]
  (when w
    (when-not (map? w)
      (fail! where ": :witnesses is {[from to] [value arg ...]}, had " (pr-str w)))
    (doseq [[k v] w]
      (when-not (and (vector? k) (= 2 (count k)) (vector? v))
        (fail! where ": a witness is [from to] [value arg ...], had " (pr-str k) " " (pr-str v)))
      (graph-known! where states ":witnesses" (first k))
      (graph-known! where states ":witnesses" (second k)))))

(defn- graph-tested!
  "Fails unless a graph's :tested t, when given, maps states, or [state
  f], to the reason they cannot be proved yet."
  [where states t]
  (when t
    (when-not (map? t)
      (fail! where ": :tested is {state \"why it cannot be proved yet\"}, or {[state f] \"why\"}, had " (pr-str t)))
    (doseq [[st why] t]
      (graph-known! where states ":tested" (if (vector? st) (first st) st))
      (when-not (and (string? why) (not (str/blank? why)))
        (fail! where ": :tested " (pr-str st) " needs the reason its edges cannot be proved yet")))))

(defn- edge-cases-shape!
  "Fails unless a step of cases tos0, a vector, is maps each with its own
  :when and :to, and no :else."
  [where from k tos0]
  (when (vector? tos0)
    (when-not (and (seq tos0)
                   (every? #(and (map? %) (contains? % :when) (contains? % :to)
                                 (not (contains? % :else)))
                           tos0))
      (fail! where ": the edge " (pr-str from) " " (pr-str k) " gives a vector of cases;"
             " each is a map with its own :when and :to, and no :else -- where no case"
             " holds the step is refused and keeps the state"))))

(defn- edge-key-shape!
  "Fails unless edge key k is [fn ArgType ...], marks the state with `_`
  at most once, and gives a projection the state alone."
  [where m from k]
  (when-not (and (vector? k) (simple-sym? (first k)))
    (fail! where ": an edge from " (pr-str from) " is keyed [fn ArgType ...], had " (pr-str k)))
  (when (< 1 (count (filter #{'_} (rest k))))
    (fail! where ": the edge " (pr-str from) " " (pr-str k) " marks the state with `_` more than once"))
  (when (and (contains? projections (first k)) (next k))
    (fail! where ": the edge " (pr-str from) " " (pr-str k) " -- `" (first k)
           "` takes the state alone, a " (pr-str (get (:states m) from)))))

(defn- change-path-step?
  "Is x a step of a :changes path into the state: a key, an index, or
  (arg i) for the step's i-th argument after the state, of n in all?"
  [n x]
  (or (keyword? x) (number? x) (string? x)
      (and (seq? x) (= 'arg (first x)) (= 2 (count x))
           (integer? (second x)) (<= 1 (second x) (dec n)))))

(defn- edge-changes-ok?
  "Is ch a nonempty vector of keys, or of paths into the state?"
  [ch n]
  (and (vector? ch) (seq ch)
       (every? #(or (keyword? %)
                    (and (vector? %) (keyword? (first %))
                         (every? (fn [x] (change-path-step? n x)) (rest %))))
               ch)))

(defn- edge-map!
  "Fails unless edge map tos, from state from keyed k, has known keys and
  its :changes, :when and :else in shape."
  [where states from k tos]
  (let [edge (str where ": the edge " (pr-str from) " " (pr-str k))
        {w :when el :else ch :changes} tos
        n (inc (count (remove #{'_} (rest k))))]
    (when-let [bad (seq (remove #{:to :when :else :changes :by :own-when} (keys tos)))]
      (fail! edge " has unknown keys " (pr-str bad) "; an edge map takes :to, :when, :else, :changes and :by"))
    (when (contains? tos :changes)
      (when-not (edge-changes-ok? ch n)
        (fail! edge ": :changes is a vector of the keys the step may change, or of paths into the"
               " state such as [:copies (arg i)], where (arg i) is the step's i-th argument after the"
               " state, 1 to " (dec n) "; had " (pr-str ch))))
    (when (or (contains? tos :when) (not (contains? tos :changes)))
      (when-shape! edge w n))
    (when (and el (not (contains? tos :when)))
      (fail! edge ": :else says what a refused step does, so it needs :when"))
    (when-not (or (nil? el) (= :keep el) (contains? states el))
      (fail! edge ": :else is :keep, the state unchanged when the guard fails, or a state, had "
             (pr-str el)))))

(defn- edge-targets!
  "Fails unless edge tos, from state from keyed k, names a nonempty
  collection of known target states."
  [where states from k tos]
  (when-not (let [tos (if (map? tos) (:to tos) tos)] (and (coll? tos) (not (map? tos)) (seq tos)))
    (fail! where ": the edge " (pr-str from) " " (pr-str k) " needs a set of target states"))
  (doseq [t (if (map? tos) (:to tos) tos)]
    (when-not (contains? states t)
      (fail! where ": the edge from " (pr-str from) " names " (pr-str t) ", which is not a state"))))

(defn- graph-edges!
  "Fails unless every edge of graph m is in shape and names its states."
  [where states m]
  (doseq [[from es] (:edges m)]
    (graph-known! where states "an edge" from)
    (when-not (map? es)
      (fail! where ": the edges from " (pr-str from) " must be a map of [fn ArgType ...] to states"))
    (doseq [[k tos0] es
            ;; a step of cases, each a map with its own :when
            :let [_ (edge-cases-shape! where from k tos0)]
            tos (if (vector? tos0) tos0 [tos0])]
      (edge-key-shape! where m from k)
      (when (map? tos)
        (edge-map! where states from k tos))
      (edge-targets! where states from k tos))))

(defn graph-rules!
  "Fails unless every state graph m's :witnesses, :tested, edges, :start
  and rules name is one of its states, each in shape."
  [where m]
  (let [states (set (keys (:states m)))]
    (graph-witnesses! where states (:witnesses m))
    (graph-tested! where states (:tested m))
    (graph-edges! where states m)
    (when-let [st (:start m)]
      (graph-known! where states ":start" (if (vector? st) (first st) st)))
    (doseq [[a b] (concat (:never m) (:before m))]
      (graph-known! where states "a rule" a)
      (graph-known! where states "a rule" b))
    (doseq [f (:final m)] (graph-known! where states ":final" f))))

(def ^:private strategies #{:symbolic :induction :rewriting})

(defn hint-opts! [where m]
  (when-not (map? m)
    (fail! where " takes a map: {:induct x :vary [y] :use [lemma ...] :strategy :symbolic :fuel n}"))
  (when-let [bad (seq (remove #{:induct :vary :use :strategy :fuel} (keys m)))]
    (fail! where " has unknown keys: " (pr-str bad) "; it takes :induct :vary :use :strategy :fuel"))
  (when (and (contains? m :strategy) (not (contains? strategies (:strategy m))))
    (fail! where ": :strategy must be one of " (pr-str (sort strategies)) ", had " (pr-str (:strategy m))))
  (when (and (contains? m :induct) (not (simple-sym? (:induct m))))
    (fail! where ": :induct names a variable of the law"))
  (when (and (contains? m :vary) (not (and (vector? (:vary m)) (every? simple-sym? (:vary m)))))
    (fail! where ": :vary is a vector of variables of the law"))
  (when (and (contains? m :vary) (contains? (set (:vary m)) (:induct m)))
    (fail! where ": the variable of the induction cannot vary in its own hypothesis"))
  (when (and (contains? m :use) (not (and (vector? (:use m)) (every? simple-sym? (:use m)))))
    (fail! where ": :use is a vector of lemma and law names"))
  (when (and (contains? m :fuel) (not (pos-int? (:fuel m))))
    (fail! where ": :fuel is a positive integer"))
  m)

(defn law-opts!
  "Check a law's options: :require sets the evidence it needs, and
  :require :tested needs :because, the reason it cannot be proved yet."
  [nm opts]
  (let [where (str "`law " nm "`")]
    (when-let [bad (seq (remove #{:require :because} (keys opts)))]
      (fail! where " has unknown options: " (pr-str bad) "; it takes :require and :because"))
    (when (contains? opts :require) (check-level! where (:require opts)))
    (when (and (= :tested (:require opts)) (not (and (string? (:because opts))
                                                     (not (str/blank? (:because opts))))))
      (fail! where " is let off proof with {:require :tested}, so it needs :because, a "
             "string saying why it cannot be proved yet"))
    (when (and (contains? opts :because) (not= :tested (:require opts)))
      (fail! where ": :because goes with :require :tested, the reason a law is only tested"))
    opts))

(def ^{:arglists '([a b])} same
  "= with NaN the same as NaN, at any depth, so that every value is the
  same as itself.  A law over a ! type -- Any!, Double!, whose values
  take in NaN -- compares with same where it means the same value; = is
  false of two NaNs, so a law that compares them with = is false there.
  The prover takes same to be what it is: reflexive, and = on values that
  hold no NaN."
  pterm/same)

(defn source-url [target]
  (let [base (-> (name target) (str/replace "-" "_") (str/replace "." "/"))]
    (or (io/resource (str base ".clj")) (io/resource (str base ".cljc"))
        (fail! "cannot find the source of `" target "` on the classpath"))))

(defn defn-parts
  "[name docstring? attrs? params body] positions for a defn form."
  [f]
  (let [[h nm & tail] f
        doc (when (string? (first tail)) (first tail))
        tail (if doc (rest tail) tail)
        attrs (when (map? (first tail)) (first tail))
        tail (if attrs (rest tail) tail)]
    {:head h :name nm :doc doc :attrs attrs :params (first tail) :body (rest tail)}))

(def subst-var
  "`form` with free occurrences of symbol `x` replaced by `e`."
  l/subst-var)

(defn guard-of
  "An edge's guard, (fn [state arg ...] test), as its test of the call's
  own arguments: each parameter replaced, all at once, by what the call
  passes in its place."
  [[_ ps body] call-args]
  (let [tmp (vec (for [i (range (count ps))] (symbol (str "guard%" i))))
        body (reduce (fn [b [p t]] (subst-var b p t)) body (map vector ps tmp))]
    (reduce (fn [b [t a]] (subst-var b t a)) body (map vector tmp call-args))))

;; --- why a value is not of its type ----------------------------------------------

(defn one-line-helpers
  "name -> [params body] for the spec's defns of one expression."
  [spec-ns]
  (try
    (into {} (for [f (book/read-forms (source-url spec-ns))
                   :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                   :let [{:keys [name params body]} (defn-parts f)]
                   :when (and (vector? params) (every? symbol? params) (not-any? #{'&} params)
                              (= 1 (count body)))]
               [name [params (first body)]]))
    (catch Throwable _ {})))
