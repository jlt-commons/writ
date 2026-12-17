(ns writ.spec.updr
  "A strengthening for an invariant that is not inductive on its own, searched for as Veil's
  `#updr` does (Karbyshev, Bjørner, Itzhaky, Rinetzky and Shoham, \"Property-directed
  inference of universal invariants or proving their absence\", JACM 2017; quint's
  veilItf.ts reads Veil's report, testFixture/veil/semaphore_updr.out and token_updr.out
  give its two outcomes).  Untrusted, as proof search is: what it finds is a `:by` the
  check then proves by the invariant's induction (writ.spec.behaviour-induction), the
  kernel included; what it proposes decides nothing.

  No SMT.  The states are enumerated, as the obligations range over them: per position the
  invariant claims, every value of its type and every value of the vars' shapes, when they
  are finite and small (writ.spec.model-search/finite-values), the transitions run through
  the real code (writ.spec.behaviour-run/var-moves).  A position whose type is not finite
  ranges over the values the model search reaches there, when it sees them all.

  The vocabulary, from the types: a Bool field of the value or a var is a proposition; a
  (Set T) field a relation over the sort T; a field of a few values, one proposition per
  value; the position is a proposition too, which no clause drops.  A set field of the value
  no transition changes is the instance's domain of its sort, as a quint `const` is (token's
  `nodes`): its elements are the ones quantified over, and a state names no element outside
  it.  Without one, the domain is every value of T.

  The search is UPDR's: frames F0 = the initial states, F1 .. FN universal clauses over the
  vocabulary.  A state of FN that breaks the invariant is blocked at N by its diagram, the
  conjunction of every literal it makes true over its elements, which a state contains when
  some injection of the diagram's elements into the state's makes each literal hold.  To
  block a diagram at i, a state of F(i-1) with a successor containing it is blocked first at
  i-1, by its own diagram; when there is none, the diagram, its literals dropped one at a
  time while no initial state and no successor of F(i-1) contains it, is the clause ¬D added
  to F1 .. Fi.  A diagram an initial state contains, or one blocked at 0, ends the search
  with an abstract counterexample: a chain of diagrams, the first in an initial state, each
  next in a successor of a state containing the one before, the last breaking the invariant
  (the paper's Proposition 5.6): no universal invariant over the vocabulary strengthens it.
  Clauses are pushed forward as Fi's states keep them; Fi = Fi+1 is an inductive invariant.

  Divergences, each forced by writ: sorts are finite, so each clause is checked over the
  sizes the types give (Veil's are unbounded; the domain field gives the sizes up to T's);
  the position is a literal, as writ's states have one; a clause is returned per position,
  `{step (fn [s v] ..)}`, which `:by` takes as an invariant's map of preds."
  (:require [clojure.string :as str]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.model-search :as ms]
            [writ.spec.vars :as vars]))

;; --- the types --------------------------------------------------------------------------------

(def max-states
  "The most states the search enumerates."
  20000)

(def max-frames
  "The most frames the search opens before it gives up."
  12)

(defn- refinement [e t] (some #(when (= t (:name %)) %) (:refines e)))

(defn- base-type
  "Type t with each refinement name it is read as its base."
  [e t]
  (loop [t t n 0]
    (if-let [r (and (symbol? t) (< n 20) (refinement e t))] (recur (:base r) (inc n)) t)))

(defn- set-sort
  "The sort of a (Set T) type, T as written, or nil."
  [e t]
  (let [t (base-type e t)]
    (when (and (seq? t) (= 'Set (first t)) (= 2 (count t))) (second t))))

(defn- field-atoms
  "The atoms of field f of source src (:value or :var) of type t: [{:kind :prop|:rel|:eq ..}]."
  [spec-ns e src f t]
  (let [bt (base-type e t)]
    (cond
      (= 'Bool bt) [{:kind :prop :src src :field f}]
      (set-sort e t) (let [srt (set-sort e t)
                           xs (ms/finite-values spec-ns e srt)]
                       (when xs [{:kind :rel :src src :field f :sort srt :elems xs}]))
      :else (let [xs (ms/finite-values spec-ns e t)]
              (when (and xs (<= (count xs) 8) (not-any? coll? xs))
                (for [x xs] {:kind :eq :src src :field f :val x}))))))

(defn- carrier
  "The type of the values at position pos of ctx's spec, or nil."
  [{:keys [e] :as ctx} pos]
  (if (keyword? pos) (get (:out e) pos) (ind/carrier-of ctx pos)))

(defn vocabulary
  "The atoms of the states at positions ps of ctx's spec: the fields of their value types
  and the vars."
  [{:keys [e spec-ns] :as ctx} ps]
  (vec (distinct
         (concat
           (for [p ps
                 :let [t (base-type e (carrier ctx p))]
                 :when (map? t)
                 [f ft] (sort-by (comp str key) t)
                 a (field-atoms spec-ns e :value f ft)]
             a)
           (for [[sym t] (bvars/declared e)
                 a (field-atoms spec-ns e :var (keyword (str sym)) t)]
             a)))))

;; --- states and diagrams -------------------------------------------------------------------------

(defn- src-of [s src] (let [m (if (= :value src) (:value s) (:vars s))] (if (map? m) m {})))

(defn- domain
  "The elements of sort srt in state s, by the domains doms ({sort field})."
  [doms sorts s srt]
  (if-let [f (get doms srt)]
    (let [d (get (src-of s :value) f)] (if (set? d) d #{}))
    (get sorts srt)))

(defn- atom-holds? [s {:keys [kind src field val]} x]
  (let [m (src-of s src)]
    (case kind
      :prop (boolean (get m field))
      :rel (contains? (let [v (get m field)] (if (set? v) v #{})) x)
      :eq (= val (get m field)))))

(defn- lit-holds?
  "Does literal l, its elements assigned by env (index -> element), hold in state s?"
  [s env {:keys [atom arg val]}]
  (= val (atom-holds? s atom (when arg (get env arg)))))

(defn contains-diagram?
  "Does state s contain diagram D: some injection of D's elements into s's domain, sort by
  sort, under which every literal of D holds?"
  [{:keys [doms sorts]} s D]
  (and (= (:pos s) (:pos D))
       (let [lits (:lits D)
             by-arg (group-by :arg lits)]
         (and (every? #(lit-holds? s {} %) (get by-arg nil))
              (let [elems (:elems D)
                    n (count elems)]
                (letfn [(go [i env used]
                          (if (= i n)
                            true
                            (let [srt (nth elems i)]
                              (some (fn [x]
                                      (when-not (contains? used [srt x])
                                        (let [env' (assoc env i x)]
                                          (and (every? #(lit-holds? s env' %) (get by-arg i))
                                               (go (inc i) env' (conj used [srt x]))))))
                                    (sort-by str (domain doms sorts s srt))))))]
                  (boolean (go 0 {} #{}))))))))

(defn diagram
  "The diagram of state s: its position, its elements (sort by sort, its domain) and every
  literal of the vocabulary over them."
  [{:keys [doms sorts vocab]} s]
  (let [elems (vec (for [srt (sort-by str (keys sorts))
                         x (sort-by str (domain doms sorts s srt))]
                     [srt x]))
        idx (into {} (map-indexed (fn [i [srt x]] [[srt x] i]) elems))]
    {:pos (:pos s)
     :elems (mapv first elems)
     :lits (vec (map-indexed #(assoc %2 :id %1) (concat
                  (for [a vocab :when (not= :rel (:kind a))
                        :when (or (not= :eq (:kind a)) (atom-holds? s a nil))]
                    {:atom a :val (atom-holds? s a nil)})
                  (for [a vocab :when (= :rel (:kind a))
                        [srt x] elems :when (= srt (:sort a))]
                    {:atom a :arg (idx [srt x]) :val (atom-holds? s a x)}))))}))

(defn- without-lit
  "Diagram D without its literal at index j, the elements no literal names any more dropped."
  [D j]
  (let [lits (vec (concat (subvec (:lits D) 0 j) (subvec (:lits D) (inc j))))
        used (sort (distinct (keep :arg lits)))
        re (into {} (map-indexed (fn [i a] [a i]) used))]
    {:pos (:pos D)
     :elems (mapv #(nth (:elems D) %) used)
     :lits (mapv #(if (:arg %) (update % :arg re) %) lits)}))

;; --- the universe ---------------------------------------------------------------------------------

(defn- cross [xss] (reduce (fn [acc xs] (for [a acc x xs] (conj a x))) [[]] xss))

(defn- explored-values
  "pos -> the values the model search of spec-ns reaches there, when it sees every state."
  [spec-ns]
  (try
    (let [g (ms/explore spec-ns {:max-states max-states})]
      (when (= :explored-all-reachable-states (get-in g [:termination :kind]))
        (reduce (fn [m {:keys [step value]}] (update m step (fnil conj #{}) value)) {} (:states g))))
    (catch Throwable _ nil)))

(defn- var-values
  "Every value of the vars' shapes, [{:name value} ..], or nil when one is not finite; nil
  for a spec without vars is [nil]."
  [spec-ns e]
  (let [ds (bvars/declared e)]
    (if (empty? ds)
      [nil]
      (let [xss (map (fn [[_ t]] (ms/finite-values spec-ns e t)) ds)]
        (when (every? some? xss)
          (for [vs (cross xss)] (zipmap (map #(keyword (str (first %))) ds) vs)))))))

(defn- initial-states
  "The states a run starts in: the first step on each value of :in, the vars as the target's
  source gives them (every value of the shape of one it gives none)."
  [spec-ns e]
  (let [first-step (ffirst (:behaviour-graph e))
        inits (ind/init-values e)
        ds (bvars/declared e)
        vss (if (empty? ds)
              [nil]
              (let [xss (map (fn [[sym t]] (if (contains? inits sym) [(get inits sym)] (ms/finite-values spec-ns e t))) ds)]
                (when (every? some? xss)
                  (for [vs (cross xss)] (zipmap (map #(keyword (str (first %))) ds) vs)))))]
    (when-let [xs (ms/finite-values spec-ns e (entry-type e))]
      (when vss (vec (for [x xs vs vss] {:pos first-step :value x :vars vs}))))))

(defn- moves-from
  "The states machine m reaches from state s in one move: its code, or an event."
  [{:keys [m refs depth]} s]
  (let [mv (try (brun/var-moves m refs depth (:pos s) [(:value s) (:vars s)]) (catch Throwable _ []))]
    (if (= :stuck mv)
      []
      (vec (for [{[p [x vs]] :to} mv] {:pos p :value x :vars vs})))))

(defn- domains
  "{sort field}: the set field of the value of each sort that no move of the universe us
  changes, the instance's domain of that sort."
  [vocab us succ]
  (let [cands (for [a vocab :when (and (= :rel (:kind a)) (= :value (:src a)))] a)
        kept? (fn [{:keys [field]}]
                (every? (fn [s] (let [d (get (src-of s :value) field)]
                                  (every? (fn [u] (let [m (src-of u :value)]
                                                    (or (not (contains? m field)) (= d (get m field)))))
                                          (get succ s))))
                        us))]
    (reduce (fn [acc a] (if (or (contains? acc (:sort a)) (not (kept? a))) acc (assoc acc (:sort a) (:field a))))
            {} (sort-by (comp str :field) cands))))

(defn- in-domain?
  "Does state s name no element of a sort outside that sort's domain?"
  [doms vocab s]
  (every? (fn [a]
            (or (not= :rel (:kind a))
                (not (contains? doms (:sort a)))
                (= [(:src a) (:field a)] [:value (get doms (:sort a))])
                (let [d (get (src-of s :value) (get doms (:sort a)))
                      xs (get (src-of s (:src a)) (:field a))]
                  (or (not (set? xs)) (and (set? d) (every? #(contains? d %) xs))))))
          vocab))

(defn- J-holds?
  "Does state s meet J, the preds of the invariant and its given strengthening at its position?"
  [spec-ns J s]
  (let [vm (:vars s)]
    (every? (fn [pr] (try (boolean (let [f (brun/pred-fn (symbol spec-ns) pr)]
                                     (if (= 2 (count (second pr))) (f (:value s) vm) (f (:value s)))))
                          (catch Throwable _ false)))
            (J (:pos s)))))

(defn system
  "The finite system the search runs over for invariant inv of spec-ns's spec: {:universe
  :init :succ :bad? :vocab :sorts :doms ..}, or {:refused why}."
  [spec-ns e inv]
  (let [ctx (assoc (bh/law-ctx e) :spec-ns spec-ns)
        ps (ind/claimed-positions e inv)
        explored (delay (explored-values spec-ns))
        values (into {} (for [p ps]
                          [p (or (ms/finite-values spec-ns e (carrier ctx p))
                                 (some-> (get @explored p) vec))]))
        vss (var-values spec-ns e)
        init (initial-states spec-ns e)
        mach {:m (brun/machine-of (symbol spec-ns) e #{}) :refs (vars/refs-of e) :depth (bh/depth-of e {})}]
    (cond
      (some (comp nil? val) values)
      {:refused (str "the values at " (str/join ", " (for [[p v] values :when (nil? v)] (str "`" p "`")))
                     " are of no finite type, nor did a search see them all")}
      (nil? vss) {:refused "a var's shape is no finite type"}
      (nil? init) {:refused "the first step's inputs, or the vars' initial values, are of no finite type"}
      (< max-states (* (reduce + (map count (vals values))) (count vss)))
      {:refused (str "more than " max-states " states to enumerate")}
      :else
      (let [all (vec (for [p ps x (get values p) vs vss] {:pos p :value x :vars vs}))
            us (vec (distinct (concat init all)))
            succ (into {} (for [s us] [s (moves-from mach s)]))
            vocab (vocabulary ctx ps)
            doms (domains vocab us succ)
            sorts (into {} (for [a vocab :when (= :rel (:kind a))] [(:sort a) (set (:elems a))]))
            J (ind/J-of e inv)
            claimed (set ps)
            us (filterv #(in-domain? doms vocab %) us)
            ;; a domain is what the elements range over, no literal of them
            dom-fields (set (for [[_ f] doms] [:value f]))]
        {:universe us :init init :succ succ
         :vocab (filterv #(not (and (= :rel (:kind %)) (contains? dom-fields [(:src %) (:field %)]))) vocab) :sorts sorts :doms doms
         :bad? (fn [s] (and (contains? claimed (:pos s)) (not (J-holds? spec-ns J s))))}))))

;; --- the search -------------------------------------------------------------------------------------

(defn- frame-states
  "The states of frame i: the initial ones at 0, else the universe's that every clause of
  level >= i keeps."
  [{:keys [universe init] :as sys} clauses i]
  (if (zero? i)
    init
    (let [cs (filter #(>= (:level %) i) clauses)]
      (filterv (fn [s] (not-any? #(contains-diagram? sys s (:D %)) cs)) universe))))

(defn- generalize
  "Diagram D with literals dropped, one at a time, while no initial state and no successor of
  a state of F (frame states) contains it; the position stays."
  [{:keys [init succ] :as sys} F D]
  (let [blocked? (fn [D'] (and (not-any? #(contains-diagram? sys % D') init)
                               (not-any? (fn [t] (some #(contains-diagram? sys % D') (get succ t))) F)))
        order (sort-by (fn [j] (let [{:keys [arg val atom]} (nth (:lits D) j)]
                                 [(if arg 0 1) (if val 1 0) (str (:field atom))]))
                       (range (count (:lits D))))]
    ;; dropping a literal renumbers the elements: walk the literals by id
    (reduce (fn [D id]
              (let [j (first (keep-indexed (fn [i l] (when (= id (:id l)) i)) (:lits D)))
                    D' (without-lit D j)]
                (if (blocked? D') D' D)))
            D
            (mapv #(:id (nth (:lits D) %)) order))))

(defn- block
  "Block diagram D at frame i: {:clauses cs} with the clauses learned, or {:chain [D ..]} an
  abstract counterexample ending at D."
  [{:keys [succ init] :as sys} clauses D i]
  (loop [clauses clauses]
    (let [F (frame-states sys clauses (dec i))
          t (first (filter (fn [t] (some #(contains-diagram? sys % D) (get succ t))) F))]
      (cond
        (nil? t) (let [g (generalize sys F D)]
                   {:clauses (conj clauses {:D g :level i})})
        (= 1 i) {:chain [(diagram sys t) D] :init-state t}
        :else (let [Dt (diagram sys t)]
                (if-let [s0 (first (filter #(contains-diagram? sys % Dt) init))]
                  {:chain [Dt D] :init-state s0}
                  (let [r (block sys clauses Dt (dec i))]
                    (if (:chain r)
                      (update r :chain conj D)
                      (recur (:clauses r))))))))))

(defn- propagate
  "Each clause of level i pushed to i+1 when every successor of Fi keeps it."
  [{:keys [succ] :as sys} clauses n]
  (reduce (fn [cs i]
            (let [F (frame-states sys cs i)]
              (mapv (fn [c] (if (and (= i (:level c))
                                     (not-any? (fn [t] (some #(contains-diagram? sys % (:D c)) (get succ t))) F))
                              (assoc c :level (inc i))
                              c))
                    cs)))
          clauses (range 1 (inc n))))

(defn- inductive?
  "Are the states meeting the invariant and clauses ds closed under the moves, and do the
  initial states meet them?"
  [{:keys [universe init succ bad?] :as sys} ds]
  (let [ok? (fn [s] (and (not (bad? s)) (not-any? #(contains-diagram? sys s %) ds)))]
    (and (every? ok? init)
         (every? (fn [s] (or (not (ok? s)) (every? ok? (get succ s)))) universe))))

(defn- needed
  "The clauses ds without those the invariant implies and those the rest make redundant."
  [{:keys [universe bad?] :as sys} ds]
  (let [ds (remove (fn [D] (not-any? #(and (not (bad? %)) (contains-diagram? sys % D)) universe)) ds)]
    (reduce (fn [keep D] (let [rest (remove #(identical? % D) keep)]
                           (if (inductive? sys rest) (vec rest) keep)))
            (vec ds) ds)))

(defn search
  "UPDR over system sys: {:found [D ..] :frame i}, {:none [D ..] :init-state s} (an abstract
  counterexample), {:violated s} (an initial state breaks it), or {:undecided why}."
  [{:keys [init bad?] :as sys} & [{:keys [frames] :or {frames max-frames}}]]
  (if-let [s (first (filter bad? init))]
    {:violated s}
    (loop [clauses [] n 1]
      (let [F (frame-states sys clauses n)]
        (if-let [s (first (filter bad? F))]
          (let [D (diagram sys s)]
            (if-let [s0 (first (filter #(contains-diagram? sys % D) init))]
              {:none [D] :init-state s0}
              (let [r (block sys clauses D n)]
                (if (:chain r) {:none (:chain r) :init-state (:init-state r)} (recur (:clauses r) n)))))
          (let [cs (propagate sys clauses n)
                closed (first (filter (fn [i] (not-any? #(= i (:level %)) cs)) (range 1 (inc n))))]
            (cond
              closed {:found (needed sys (mapv :D (filter #(> (:level %) closed) cs))) :frame closed}
              (>= n frames) {:undecided (str "no inductive frame within " frames " frames")}
              :else (recur cs (inc n)))))))))

;; --- the clauses as predicates ----------------------------------------------------------------------

(defn- field-form [src f] (list f (if (= :value src) 's 'v)))

(defn- lit-form [{:keys [atom arg val]}]
  (let [{:keys [kind src field]} atom
        f (field-form src field)
        t (case kind
            :prop f
            :rel (list 'contains? f (symbol (str "x" arg)))
            :eq (list '= f (:val atom)))]
    (if val t (list 'not t))))

(defn- negated [{:keys [val] :as l}] (assoc l :val (not val)))

(defn clause-form
  "The body of clause ¬D, over s (the value) and v (the vars): for every distinct elements of
  D's sorts, some literal of D is false."
  [{:keys [doms sorts]} D]
  (let [lits (:lits D)
        ;; an element some positive relation names ranges over that relation's set
        over (into {} (for [i (range (count (:elems D)))]
                        [i (first (filter #(and (= i (:arg %)) (:val %)) lits))]))
        body-lits (remove (set (vals over)) lits)
        distinct* (for [i (range (count (:elems D))) j (range i)
                        :when (= (nth (:elems D) i) (nth (:elems D) j))]
                    (list '= (symbol (str "x" j)) (symbol (str "x" i))))
        ds (concat distinct* (map (comp lit-form negated) body-lits))
        body (case (count ds) 0 false 1 (first ds) (cons 'or ds))]
    (reduce (fn [inner i]
              (let [srt (nth (:elems D) i)
                    range* (if-let [l (get over i)]
                             (field-form (:src (:atom l)) (:field (:atom l)))
                             (if-let [f (get doms srt)]
                               (field-form :value f)
                               (into (sorted-set-by #(compare (str %1) (str %2))) (get sorts srt))))]
                (list 'every? (list 'fn [(symbol (str "x" i))] inner) range*)))
            body
            (reverse (range (count (:elems D)))))))

(defn- reads-vars? [form] (boolean (some #{'v} (tree-seq coll? seq form))))

(defn by-form
  "The `:by` entry clauses Ds make: {position (fn [s] ..) | (fn [s v] ..)}, one pred per
  position, the conjunction of its clauses."
  [sys Ds]
  (into (sorted-map-by #(compare (str %1) (str %2)))
        (for [[p ds] (group-by :pos Ds)
              :let [bodies (map #(clause-form sys %) ds)
                    body (if (= 1 (count bodies)) (first bodies) (cons 'and bodies))]]
          [p (list 'fn (if (reads-vars? body) '[s v] '[s]) body)])))

(defn structure
  "Diagram D as a report gives it: its position, its elements and the literals that hold."
  [D]
  {:at (:pos D)
   :elements (vec (map-indexed (fn [i srt] [(symbol (str "x" i)) srt]) (:elems D)))
   :literals (mapv lit-form (:lits D))})

(defn strengthen
  "A strengthening of invariant inv of spec-ns's spec e that makes it inductive: {:found
  [clause-form ..] :by {position pred} :frame i}, {:none [structure ..]} when no universal
  one exists over the vocabulary, {:violated state}, {:undecided why} or {:refused why}."
  ([spec-ns e inv] (strengthen spec-ns e inv {}))
  ([spec-ns e inv opts]
   (let [sys (system spec-ns e inv)]
     (if (:refused sys)
       sys
       (let [r (search sys opts)]
         (cond
           (:found r) (if (empty? (:found r))
                        {:found [] :frame (:frame r)}
                        {:found (mapv (fn [D] {:at (:pos D) :clause (clause-form sys D)}) (:found r))
                         :by (by-form sys (:found r))
                         :frame (:frame r)})
           (:none r) {:none (mapv structure (:none r)) :init-state (:init-state r)}
           :else r))))))
