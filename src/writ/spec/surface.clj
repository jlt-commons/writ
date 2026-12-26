(ns writ.spec.surface
  "The spec surface's state and the checks its macros run: the registry
  of specs and proofs, signatures, and the shape of a `graph`."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [writ.arity :as arity]
            [clojure.walk :as walk]
            [writ.book :as book]
            [writ.kind :as kind]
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

;; --- binders typed by the signatures they fill --------------------------------

(defn- type-form?
  "Is x, in a quantifier's binder vector, a type rather than a binder
  name?  A type is a list, a map, a capitalised symbol (Nat, Sorted), or
  a literal (:open, \"low\", 3, true)."
  [x]
  (or (seq? x) (map? x) (kind/literal-type? x)
      (and (symbol? x) (nil? (namespace x)) (Character/isUpperCase (first (name x))))))

(defn parse-binders
  "[[name type-or-nil] ...] of a quantifier's binder vector, where a name
  may go without its type."
  [bs]
  (loop [bs (seq bs), out []]
    (if-let [[b & more] bs]
      (if (and (seq more) (type-form? (first more)))
        (recur (next more) (conj out [b (first more)]))
        (recur (seq more) (conj out [b nil])))
      out)))

(defn- slot-types
  "The param types of signed fns that binder x fills as a direct argument
  in form."
  [form x anns]
  (distinct
    (for [c (tree-seq coll? seq form)
          :when (and (seq? c) (symbol? (first c)) (contains? anns (symbol (name (first c)))))
          :let [ps (:params (get anns (symbol (name (first c)))))]
          [i a] (map-indexed vector (rest c))
          :when (and (= x a) (< i (count ps)))]
      (nth ps i))))

(defn infer-binders
  "prop with each binder of a forall or exists that has no type given the
  type of the param slot it fills in a call of a signed fn, from anns.
  Throws when one fills no slot, or slots of different types."
  [prop anns]
  (walk/prewalk
    (fn [f]
      (if (and (seq? f) (contains? '#{forall exists} (first f)) (vector? (second f)))
        (let [[q bs & body] f
              typed (vec (mapcat (fn [[x t]]
                                   (if t
                                     [x t]
                                     (let [ts (slot-types body x anns)]
                                       (cond
                                         (= 1 (count ts)) [x (first ts)]
                                         (empty? ts)
                                         (fail! "give `" x "` a type: it is passed to no signed fn of the "
                                                "target, so writ cannot tell what it ranges over")
                                         :else
                                         (fail! "give `" x "` a type: it fills slots of types "
                                                (str/join " and " (sort (map pr-str ts))))))))
                                 (parse-binders bs)))]
          (list* q typed body))
        f))
    prop))

(defn- untyped-binder?
  "Does prop have a binder with no type?"
  [prop]
  (some (fn [f] (and (seq? f) (contains? '#{forall exists} (first f)) (vector? (second f))
                     (some (comp nil? second) (parse-binders (second f)))))
        (tree-seq coll? seq prop)))

(defn- resolve-law
  "A law with its binders typed from anns, as far as they can be: one
  whose binders fill no signed slot yet waits, :pending, for a later ann.
  Two slots of different types are an error at once."
  [law anns]
  (let [raw (or (:raw-prop law) (:prop law))]
    (if-not (untyped-binder? raw)
      law
      (try
        (-> law (assoc :prop (infer-binders raw anns) :raw-prop raw) (dissoc :pending))
        (catch clojure.lang.ExceptionInfo e
          (if (str/includes? (ex-message e) "passed to no signed fn")
            (assoc law :raw-prop raw :pending (ex-message e))
            (throw (ex-info (str (ex-message e) ", in law `" (:name law) "`") (ex-data e)))))))))

(declare derive-graph members state-name with-type-steps)

(defn default-graph-name
  "The name of a state graph that gives none: its target's last part."
  [e]
  (symbol (last (str/split (str (:target e)) #"\."))))

(defn- value-state? [x] (not (symbol? x)))

(defn- value-machines
  "The graphs of spec e whose states are values, each [name m] with m
  {:step :start :transitions :final :never :before :states :events}, the
  `never` and `before` of values each going to every such graph that has
  both its states; and the errors of those that name a state no such
  graph has."
  [e]
  (let [gs (vec (for [[nm m] (:value-graphs e)] [nm m]))
        states-of (fn [{:keys [start transitions final states]}]
                    (set (concat [start] (keys transitions) (mapcat vals (vals transitions)) final states)))
        rules (filter (fn [[_ a b]] (and (value-state? a) (value-state? b))) (:state-rules e))
        errs (for [[k a b] rules
                   :when (not-any? (fn [[_ m]] (every? (states-of m) [a b])) gs)]
               (str "`(" (name k) " " (pr-str a) " " (pr-str b) ")` names a state no `graph` of values has"))]
    [(mapv (fn [[nm m]]
             (let [st (states-of m)
                   mine (fn [kind] (vec (for [[k a b] rules :when (and (= kind k) (st a) (st b))] [a b])))]
               [nm (cond-> m
                     (seq (mine :never)) (assoc :never (mine :never))
                     (seq (mine :before)) (assoc :before (mine :before)))]))
           gs)
     (vec errs)]))

(defn- join-sigs
  "One signature for a fn of several ann clauses: at each position the
  one type all clauses give, or an (Or ...) of them."
  [sigs]
  (let [value? #(and (seq? %) (= 'quote (first %)))
        ;; a clause that passes the spec's own value says what the fn does
        ;; with that value, not what it takes: it types nothing
        typed (remove #(some value? (:params %)) sigs)
        sigs (if (seq typed) typed (map (fn [s] (update s :params #(mapv (fn [t] (if (value? t) 'Any t)) %))) sigs))
        one (fn [ts] (let [ts (distinct (mapcat members ts))]
                       (if (= 1 (count ts)) (first ts) (apply list 'Or ts))))]
    {:params (apply mapv (fn [& ts] (one ts)) (map :params sigs))
     :ret (one (map :ret sigs))}))

(declare state-param state-name)

(defn- clause-sig
  "The signature an ann clause stands for: a guarded step that is refused
  returns its state, or the :else state, so that is among its results."
  [decl {:keys [sig edge]}]
  (let [guarded? (or (contains? edge :when) (contains? edge :cases) (contains? edge :by))
        ps (:params sig)]
    (if (and guarded? (seq ps))
      (let [kept (let [el (get edge :else :keep)] (if (= :keep el) (nth ps (state-param decl ps)) el))]
        (update sig :ret (fn [r] (let [ms (distinct (concat (members r) (members kept)))]
                                   (if (= 1 (count ms)) (first ms) (apply list 'Or ms))))))
      sig)))

(defn rederive
  "e with its fns' signatures and its graph made again from its anns and
  graph rules, and the laws whose binders wait on a signature typed.  A
  graph that does not hold together is kept as :graph-error, said when
  the spec is checked, since the forms that complete it may come later."
  [e]
  (let [decl (into (set (map :name (:refines e))) (map second (:data e)))
        ;; the step forms give the anns' edges; one that fails leaves the
        ;; graph unmade, said when the spec is checked
        [e step-error] (try [(with-type-steps e (-> decl
                                                    (into (map :name (:writ.spec/uses-refines e)))
                                                    (into (map second (:writ.spec/uses-data e)))))
                             nil]
                            (catch clojure.lang.ExceptionInfo x [e (ex-message x)]))
        e (update e :anns merge
                  (into {} (for [[f cls] (:clauses e)
                                 :let [sigs (distinct (map #(clause-sig decl %) cls))
                                       typed (remove (fn [sg] (some #(and (seq? %) (= 'quote (first %))) (:params sg))) sigs)]]
                             ;; a fn of several anns keeps each: a call must
                             ;; fit one, and its result each one it fits
                             [f (cond-> (join-sigs sigs)
                                  (< 1 (count typed)) (assoc :clauses (vec typed)))])))
        e (update e :laws (fn [ls] (mapv #(if (:pending %) (resolve-law % (:anns e)) %) ls)))]
    (try (let [_ (when step-error (fail! step-error))
               g (derive-graph e)
               ;; an `at` of a type is an invariant of that state of the graph
               invs (vec (for [[t b p] (:state-ats e)]
                           [(or (first g) (default-graph-name e)) (state-name t) b p t]))
               [machines errs] (value-machines e)]
           (when (seq errs) (fail! (str/join "\n" errs)))
           (assoc e :graphs (if g [g] []) :graph-error nil :invariants invs :machines machines))
         (catch clojure.lang.ExceptionInfo x
           (assoc e :graphs [] :graph-error (ex-message x) :machines [])))))

(def ^:private appended
  "Registry kinds that each append the value to a vector of the entry."
  {:calls :calls :flow :flows :value-graph :value-graphs :state-rule :state-rules :state-at :state-ats
   :loop-spec :loop-specs :question :questions :assume-law :assumptions :reject :rejects
   :effects :effects :fake :fakes :store :stores :shell-law :shell-laws :fault :faults :recorded :recordings :runner :runners
   :outcomes :behaviour-outcomes :step-law :behaviour-step-laws :pattern :behaviour-patterns
   :type-step :type-steps :step-map :behaviour-step-maps :step-state :behaviour-step-states
   :passes :behaviour-passes :on :behaviour-ons :invariant-decl :behaviour-invariants
   :model-check :behaviour-model-checks
   :fair-decl :behaviour-fair :temporal-decl :behaviour-temporals})

(defn- register-refine
  "e with refinement v: one the spec writes stands over a constructor's."
  [e v]
  (let [rs (or (:refines e) [])
        same (filter #(= (:name v) (:name %)) rs)]
    (cond
      (and (:ctor v) (some (complement :ctor) same)) e
      (and (not (:ctor v)) (some :ctor same))
      (assoc e :refines (conj (vec (remove #(and (:ctor %) (= (:name v) (:name %))) rs)) v))
      :else (assoc e :refines (conj rs v)))))

(defn- clause-key
  "The key an ann clause of f with n params is kept under in entry e: f,
  or f%n once f has anns of more than one arity."
  [e f n]
  (let [old (first (get-in e [:clauses f]))]
    (if (or (and old (= n (count (:params (:sig old)))))
            (and (nil? old) (not-any? #(= f (first (arity/split-name %))) (keys (:clauses e)))))
      f
      (arity/arity-name f n))))

(defn- split-arities
  "Entry e ready for an ann clause of f with n params.  A clause of
  another number of params than f's signs another arity: f's clauses,
  signature and contract then move to f%k, k their count."
  [e f n]
  (let [old (first (get-in e [:clauses f]))
        k (some-> old :sig :params count)]
    (if (and k (not= n k))
      (let [fk (arity/arity-name f k)]
        (cond-> (-> e
                    (update :clauses dissoc f) (assoc-in [:clauses fk] (get-in e [:clauses f]))
                    (update :anns dissoc f))
          (contains? (:contracts e) f)
          (-> (update :contracts dissoc f) (assoc-in [:contracts fk] (get-in e [:contracts f])))))
      e)))

(defn- register-clause
  "e with ann clause [nm sig edge contract].  Clauses of different numbers
  of params sign different arities of a multi-arity fn, each kept as nm%n."
  [e [nm s edge contract]]
  (let [n (count (:params s))
        e (split-arities e nm n)
        k (clause-key e nm n)
        cls (conj (get-in e [:clauses k] []) {:sig s :edge edge})]
    (when (and (seq contract) (contains? (:contracts e) k))
      (fail! "`ann " nm "` gives :requires, :ensures or :decreases in more than one"
             " clause of " n " argument(s); give them once"))
    (cond-> (assoc-in e [:clauses k] cls)
      (seq contract) (assoc-in [:contracts k] contract))))

(defn- once
  "What a second form of kind k says, for the kinds a spec gives once; nil for any other."
  [k v]
  (case k
    :graph-rules (str "a spec has one `graph`; `" (first v) "` is its second")
    :behaviour-graph "a spec has one `graph`; this is its second"
    :behaviour-vars "a spec has one `vars`; this is its second"
    nil))

(defn- register-one
  "Registry entry e with value v of kind k."
  [e k v]
  (cond
    (appended k) (update e (appended k) (fnil conj []) v)
    (once k v) (if (get e k) (fail! (once k v)) (assoc e k v))
    :else
    (case k
      :target (merge {:target (first v) :data [] :anns {} :laws [] :calls [] :machines []
                      :refines [] :graphs []}
                     (second v))
      :refine (register-refine e v)
      ;; [R fields]: refinement R is defrecord R's type
      :record (let [[r fields] v]
                (-> e
                    (assoc-in [:records r] fields)
                    (update :refines (fn [rs] (mapv #(cond-> % (= r (:name %)) (assoc :record true))
                                                    rs)))))
      :data (update e :data conj v)
      :recommends (let [[f opts] v]
                    (when (contains? (:recommends e) f)
                      (fail! "duplicate `recommends` declaration for `" f "`"))
                    (assoc-in e [:recommends f] opts))
      :assume-fn (assoc-in e [:assumes (first v)] (second v))
      :clause (register-clause e v)
      :behaviour-joins (assoc e :behaviour-joins v)
      :brand (update e :refines (fn [rs] (mapv #(if (= v (:name %)) (assoc % :brand true) %) rs)))
      :law (update e :laws conj (resolve-law v (:anns e))))))

(defn -register! [spec-ns k v]
  (swap! registry update spec-ns
         (fn [e]
           (cond-> (register-one e k v)
             (contains? #{:clause :graph-rules :refine :brand :data :value-graph :state-rule :state-at :type-step} k)
             rederive)))
  nil)

(def ^:dynamic *unprobed*
  "True while a law runs whose trials say nothing of which cases the
  code's laws try: a totality law, which runs the fn on any input of its
  ann, not on the cases a law about its meaning picks."
  false)

(def levels
  "What a law's evidence may be, strongest first.  A law is proved when the
  prover proves it, when it is closed and evaluates to true, or when an
  existential has a witness; tested when it only ran on generated inputs.
  :total asks for proof of every law, each signed fn's totality included,
  which :proved leaves tested."
  [:total :proved :tested])

(defn check-level! [where lv]
  (when-not (some #{lv} levels)
    (fail! where ": :require must be :total, :proved or :tested, had: " (pr-str lv))))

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

(def rule-keys
  "What a graph says beside its steps, which are the anns."
  #{:start :never :before :final :tested :witnesses :runs :depth :actors :model})

(defn- validate-graph!
  "Check a graph map, as the ann clauses and graph rules make it: its
  states, edges and rules name one another, and each guard, frame,
  witness and reason has its shape."
  [nm m]
  (let [where (str "`graph " nm "`")]
    (graph-shape! where nm m)
    (graph-rules! where m)
    nil))

(defn- state-name
  "The keyword a type is known by as a state: its name in lower case,
  InStock as :in-stock, or for a type built of others the names in it
  joined, (List Nat) as :list-nat."
  [t]
  (let [kebab #(str/lower-case (str/replace % #"([a-z0-9])([A-Z])" "$1-$2"))]
    (keyword (if (symbol? t)
               (kebab (name t))
               (str/join "-" (keep #(cond (symbol? %) (kebab (name %)) (keyword? %) (name %))
                                   (tree-seq coll? seq t)))))))

(defn members
  "The types an (Or ...) is one of; any other type, itself."
  [t]
  (if (and (seq? t) (= 'Or (first t))) (mapcat members (rest t)) [t]))

(defn state-param
  "Which of a step's parameters ps takes the state: the first of a type
  in decl, the spec's declared types, else the first."
  [decl ps]
  (or (first (keep-indexed (fn [i t] (when (some decl (members t)) i)) ps)) 0))

(defn- graph-builder
  "The mutable parts a graph is built in from the declared types decl:
  its states and edges, and add! and targets, which name a type's state,
  or a result type's states, adding them."
  [decl]
  (let [states (atom {})
        add! (fn [t] (let [k (state-name t)]
                       (when-let [t0 (get @states k)]
                         (when (not= t0 t)
                           (fail! "the states " (pr-str t0) " and " (pr-str t) " share the name " k
                                  "; name one of them with (refine Name Type)")))
                       (swap! states assoc k t)
                       k))]
    {:decl decl :states states :edges (atom {}) :tested (atom {})
     :add! add! :targets (fn [t] (set (map add! (members t))))}))

(defn- step-clauses
  "The ann clauses of e that are steps: from a declared type into one, or
  with step options.  An ann whose result is plain -- a query, a count --
  or that builds a value from plain ones is a signature only, and so is
  one over a type the graph's states refine, the fn's signature across
  them all."
  [e decl]
  (let [names? (fn [t] (boolean (some decl (tree-seq coll? seq t))))
        src-of (fn [sig] (members (nth (:params sig) (state-param decl (:params sig)))))
        step? (fn [{:keys [sig edge]}]
                (let [ps (:params sig)]
                  (and (seq ps)
                       (or (seq edge)
                           ;; into one: a result that is a declared type, or
                           ;; one of several; a tuple that only holds one is a
                           ;; value built, not a state
                           (and (names? (nth ps (state-param decl ps)))
                                (some decl (members (:ret sig))))))))
        steps (for [[_ cls] (:clauses e), c cls :when (step? c)] c)
        in-steps (set (for [{:keys [sig]} steps, t (concat (src-of sig) (members (:ret sig)))] t))
        bases (into {} (map (juxt :name :base)) (concat (:writ.spec/uses-refines e) (:refines e)))
        above (fn [t] (set (take-while some? (rest (iterate #(let [b (get bases %)] (when (symbol? b) b)) t)))))
        wide? (fn [{:keys [sig]}] (some (fn [s] (some (above s) (src-of sig))) in-steps))]
    (for [[f cls] (sort-by key (:clauses e))
          {:keys [edge] :as c} cls
          :when (and (step? c) (not (and (empty? edge) (wide? c))))]
      [f c])))

;; --- the step forms of a graph of types: when, changes, by ----------------------------

(defn step-label
  "How a step form names itself in a message: `when withdraw`, `changes
  [Open withdraw]`."
  [kind step]
  (str "`" (name kind) " " (if (vector? step) (str "[" (str/join " " step) "]") step) "`"))

(defn- step-fn-of [step] (if (vector? step) (second step) step))

(defn- base-name [f] (or (first (arity/split-name f)) f))

(defn- step-guard!
  "Fail unless guard g of form `where` is (fn [state arg ...] test)
  taking the fn's n arguments, or the name of a fn."
  [where g n]
  ;; any other shape is the graph's to refuse, as for any guard
  (when (and (seq? g) (= 'fn (first g)) (= 3 (count g)) (vector? (second g))
             (not= n (count (second g))))
    (fail! where ": the guard takes the fn's " n " argument(s), in the fn's order, the state"
           " among them; had " (pr-str (second g)))))

(defn- per-target!
  "Fail unless map m of form `where` keys only targets ts of the step of f."
  [where f ts m]
  (doseq [t (keys m)]
    (when-not (contains? ts t)
      (fail! where " names " (pr-str t) ", which `" f "` does not land in; its targets are "
             (str/join ", " (map pr-str (sort-by str ts)))))))

(defn- check-step-guard!
  "Fail unless guard w of the step forms of f (labelled by its form ws),
  for a fn of n arguments landing in ts, is well formed."
  [f ws w n ts]
  (if (map? w)
    (do (when-not (seq w) (fail! (step-label :when ws) " gives no guard"))
        (per-target! (step-label :when ws) f ts w)
        (doseq [g (vals w)] (step-guard! (step-label :when ws) g n)))
    (when w (step-guard! (step-label :when ws) w n))))

(defn- check-per-target!
  "Fail where a frame or a set of roles is given per target without the
  step's cases, or for a target the guard map w gives no guard."
  [w per-target]
  (doseq [[what lbl x] per-target :when (map? x)]
    (when-not (map? w)
      (fail! lbl ": a " what " per target needs the step's cases,"
             " a `when` that maps each target to its guard"))
    (doseq [t (keys x) :when (not (contains? w t))]
      (fail! lbl " names " (pr-str t) ", which the step's `when` gives no guard"))))

(defn- type-step-edge
  "The edge options of ann clause {:keys [sig]} of f that its step forms
  ops, each [kind step v opts], give: a guard and its :else, the step's
  :cases when the guard is a map of targets, its frame and its roles."
  [f {:keys [sig]} ops]
  (doseq [[k xs] (group-by first ops) :when (next xs)]
    (fail! (step-label k (second (first xs))) ": `" f "` has two `" (name k) "`s for one step;"
           " give one, a map of its targets for a step of cases"))
  (let [{[[_ ws w {el :else}]] :when [[_ cs ch]] :changes [[_ bs by]] :by} (group-by first ops)
        per (fn [x t] (if (map? x) (get x t) x))]
    (check-step-guard! f ws w (count (:params sig)) (set (members (:ret sig))))
    (check-per-target! w [["frame" (when ch (step-label :changes cs)) ch]
                          ["set of roles" (when by (step-label :by bs)) by]])
    (when (and (some? el) (not (or (= :keep el) (simple-sym? el))))
      (fail! (step-label :when ws) ": :else is :keep, the state unchanged when the guard fails,"
             " or the state it lands in instead; had " (pr-str el)))
    (if (map? w)
      {:cases (vec (for [[t g] w]
                     (cond-> {:when g :to t}
                       (some? (per ch t)) (assoc :changes (per ch t))
                       (some? (per by t)) (assoc :by (per by t)))))}
      (cond-> {}
        w (assoc :when w)
        (some? el) (assoc :else el)
        ch (assoc :changes ch)
        by (assoc :by by)))))

(declare step-clauses)

(defn- with-type-steps
  "e with each ann clause's edge options the step forms (`when`,
  `changes`, `by`) give it.  A form names a step by its fn, every ann of
  it that is a step, or [State fn], the ann that steps from State; one
  that names no step fails."
  [e decl]
  (let [e (update e :clauses update-vals (fn [cls] (mapv #(assoc % :edge {}) cls)))
        ops (:type-steps e)
        natural (set (for [[f c] (step-clauses e decl)] [f (:sig c)]))
        src-of (fn [sig] (set (members (nth (:params sig) (state-param decl (:params sig))))))
        names? (fn [[_ step] f c]
                 (and (= (step-fn-of step) (base-name f))
                      (or (symbol? step) (contains? (src-of (:sig c)) (first step)))
                      ;; a signature over the states' base is not the step, unless
                      ;; the fn has no other
                      (or (contains? natural [f (:sig c)])
                          (not-any? (fn [[g _]] (= (base-name g) (step-fn-of step))) natural))))
        named (fn [f c] (filter #(names? % f c) ops))]
    (doseq [[k step :as op] ops
            :when (not-any? (fn [[f cls]] (some #(names? op f %) cls)) (:clauses e))]
      (fail! (step-label k step) " names no step of the graph: no `ann` of `" (step-fn-of step) "` steps"
             (if (vector? step) (str " from " (first step)) " from a state")))
    (update e :clauses
            (fn [cs] (into {} (for [[f cls] cs]
                                [f (mapv #(let [os (named f %)]
                                            (if (seq os) (assoc % :edge (type-step-edge f % os)) %))
                                         cls)]))))))

(defn- edge-value
  "What an edge maps to: its target states, or its guard and frame with
  them."
  [{:keys [add! targets]} edge tos]
  (cond
    (:cases edge) (mapv #(assoc % :to (targets (:to %))) (:cases edge))
    (some #(contains? edge %) [:when :changes :by :else])
    (cond-> (assoc (select-keys edge [:when :else :changes :by]) :to tos)
      (and (contains? edge :else) (not= :keep (:else edge))) (update :else add!))
    :else tos))

(defn- add-step!
  "Add the edges of ann clause {:keys [sig edge]} of fn f to builder b."
  [{:keys [decl add! targets edges tested] :as b} f {:keys [sig edge]}]
  (let [ps (:params sig)
        p (state-param decl ps)
        k (into [f] (if (zero? p) (rest ps) (assoc ps p '_)))
        v (edge-value b edge (targets (:ret sig)))]
    (doseq [src (members (nth ps p))]
      (let [from (add! src)]
        (when (contains? (get @edges from) k)
          (fail! "`" f "` has two `ann`s that step from " (pr-str src) " with the same arguments"))
        (swap! edges assoc-in [from k] v)
        (when-let [why (:tested edge)] (swap! tested assoc [from f] why))))))

(defn- add-projections!
  "A tuple result is a state whose parts are states too, when they are of
  a state's own type: first, second and last take them out."
  [e {:keys [states edges]}]
  (let [refs (into {} (map (juxt :name identity)) (concat (:writ.spec/uses-refines e) (:refines e)))
        base (fn base [t] (let [r (get refs t)] (if r (base (:base r)) t)))
        ;; a state by its type, or by the type an alias of it names: a
        ;; part no step goes from or into is not a state of its own
        state-of (fn [pt]
                   (some (fn [[k t]] (when (or (= t pt) (and (true? (:pred (get refs t))) (= (base t) pt))) k))
                         (sort-by key @states)))]
    (doseq [[k rt] (sort-by key @states)
            :let [tt (base rt)]
            :when (and (seq? tt) (= 'Tuple (first tt)))
            :let [parts (vec (rest tt))]
            [proj i] [['first 0] ['second 1] ['last (dec (count parts))]]
            :when (and (< i (count parts)) (or (not= 'last proj) (< 2 (count parts))))
            :let [to (state-of (nth parts i))]
            :when (and to (not= to k))]
      (swap! edges assoc-in [k [proj]] #{to}))))

(defn- resolve-rules
  "Graph nm's rules with each type they name as its state: a state some
  ann steps from or into, or a declared type, a state no step may reach."
  [nm rules {:keys [decl states add!]}]
  (let [ref (fn [what t]
              (let [k (state-name t)]
                (when-not (or (= t (get @states k)) (contains? decl t))
                  (fail! "`graph " nm "`: " what " names " (pr-str t) ", which no `ann` steps from"
                         " or into and the spec does not declare"))
                (add! t)))
        pair (fn [what [a b]] [(ref what a) (ref what b)])]
    (cond-> rules
      (contains? rules :start) (update :start #(if (vector? %) [(ref ":start" (first %)) (second %)] (ref ":start" %)))
      (contains? rules :final) (update :final #(mapv (partial ref ":final") %))
      (contains? rules :never) (update :never #(mapv (partial pair ":never") %))
      (contains? rules :before) (update :before #(mapv (partial pair ":before") %))
      (contains? rules :witnesses) (update :witnesses #(into {} (for [[k v] %] [(pair ":witnesses" k) v])))
      (contains? rules :tested)
      (update :tested #(into {} (for [[k why] %]
                                  [(if (vector? k) [(ref ":tested" (first k)) (second k)] (ref ":tested" k)) why]))))))

(defn- derive-graph
  "The spec's graph as a map of states and edges, from its anns, each a
  step, and its graph rules; nil when it has neither."
  [e]
  (let [rules-entry (:graph-rules e)]
    (when (or rules-entry (seq (:clauses e)) (seq (:state-ats e))
              (some (fn [[_ a b]] (and (symbol? a) (symbol? b))) (:state-rules e)))
      (let [decl (-> (set (map :name (concat (:refines e) (:writ.spec/uses-refines e))))
                     (into (map second (concat (:data e) (:writ.spec/uses-data e)))))
            b (graph-builder decl)]
        (doseq [[f c] (step-clauses e decl)] (add-step! b f c))
        (add-projections! e b)
        (let [;; unnamed, the graph takes its target's name
              [nm rules] (or rules-entry [(default-graph-name e) {}])
              ;; a `never` or `before` of types is a rule of this graph
              type-rules (filter (fn [[_ a b]] (and (symbol? a) (symbol? b))) (:state-rules e))
              rules (reduce (fn [r [k a b]] (update r k (fnil conj []) [a b])) rules type-rules)
              rules (resolve-rules nm rules b)
              m (cond-> (assoc rules :states @(:states b) :edges @(:edges b))
                  (seq @(:tested b)) (update :tested merge @(:tested b)))
              m (by->when (str "`graph " nm "`") m)]
          (validate-graph! nm m)
          ;; anns of no step and no graph form: no graph
          (when (or rules-entry (seq type-rules) (seq (:state-ats e)) (seq (:edges m)))
            [nm m]))))))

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

(defn plain-params
  "fn form p with each destructuring parameter, (fn [[u os] v] ..), a name
  of its own bound in a let around the body to what it destructures, (fn
  [p__d0 v] (let [[u os] p__d0] ..)): a predicate is applied by putting
  its arguments in place of its parameters.  p as it is when it has none,
  or is no (fn [..] body)."
  [p]
  (if (and (seq? p) (= 'fn (first p)) (= 3 (count p)) (vector? (second p))
           (not-any? #{'&} (second p))
           (some #(or (vector? %) (map? %)) (second p)))
    (let [ps (vec (map-indexed (fn [i x] (if (or (vector? x) (map? x)) (symbol (str "p__d" i)) x)) (second p)))
          binds (vec (mapcat (fn [x y] (when (not= x y) [x y])) (second p) ps))]
      (list 'fn ps (list 'let binds (nth p 2))))
    p))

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
