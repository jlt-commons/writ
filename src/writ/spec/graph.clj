(ns writ.spec.graph
  "State graphs: the laws a graph's edges give, its shape and type
  checks, runs from its start, and its diagram."
  (:require [clojure.string :as str]
            [writ.spec.env-graph :as env]
            [writ.arity :as arity]
            [writ.kind :as kind]
            [clojure.test.check.generators :as gen]
            [writ.spec.surface :refer [fail! guard-of projections registry subst-var]]
            [writ.spec.prop :refer [conforms? desugar plain try-prove]]
            [writ.spec.gen :refer [type->gen]]
            [writ.spec.laws :refer [eval-in]]
            [writ.spec.static :refer [erase refines-of]]
            [writ.spec.calls :refer [call-graph find-path no-final-error reachable show-path table-edges]]))

;; --- graphs -----------------------------------------------------------------------

(defn graph-edges
  "Each edge of a graph as {:from :f :args :pos :key :tos}: the types of the
  arguments beside the state, the state's position among the fn's
  parameters (where `_` marks it, else first), the edge's key as written,
  and its targets in the order the graph lists its states."
  [[_ m]]
  ;; a step of several cases, [{:when ... :to ...} ...], is an edge per
  ;; case, each knowing every case's guard and targets
  (for [[from es] (:edges m), [[f & args :as k] v0] es
        [i v] (if (vector? v0) (map-indexed vector v0) [[nil v0]])
        :let [tos (if (map? v) (:to v) v)
              in-order #(filterv (set %) (keys (:states m)))]]
    (cond-> {:from from :f f :args (vec (remove #{'_} args)) :key k
             :pos (or (first (keep-indexed #(when (= '_ %2) %1) args)) 0)
             :tos (in-order tos)}
      (and (map? v) (:when v)) (assoc :guard (:when v) :else (or (:else v) :keep)
                                      :by (:by v) :own-when (:own-when v))
      (and (map? v) (:changes v)) (assoc :changes (:changes v))
      i (assoc :case (inc i)
               :cases (mapv (fn [c] {:guard (:when c) :tos (in-order (:to c))}) v0)))))

(defn- insert-at [v i x] (vec (concat (take i v) [x] (drop i v))))

(defn- fixed-arg?
  "An edge argument written 'name: not a type to generate, but the spec's
  own value of that name, passed as is -- how an edge gives a fn a fn
  argument, a comparator or a guard, which cannot be generated."
  [a]
  (and (seq? a) (= 'quote (first a)) (symbol? (second a))))

(defn arg-var
  "A law's name for argument i, of type t: the type's name in lower case,
  unless that is taken or a clojure.core fn a law may call (`keyword`,
  `int`)."
  [t i taken]
  (let [base (if (symbol? t) (str/lower-case (name t)) (str "arg" i))
        v (symbol base)]
    (if (or (contains? taken v) (contains? (ns-publics 'clojure.core) v)) (symbol (str base i)) v)))

(defn- invariants-of
  "The predicates the spec's invariants give state `s` of graph `g`, each
  as [binder pred]."
  [invs g s]
  (for [[g' s' [b] pred] invs :when (and (= g g') (= s s'))] [b pred]))

(defn- guard-clauses
  "The clauses of a guard's test: the parts of a top-level `and`, or
  nothing when there is only one."
  [test]
  (when (and (seq? test) (= 'and (first test)) (< 2 (count test)))
    (vec (rest test))))

(defn- obligation-edges
  "The edges of graph g a law is written for.  A [first] edge out of a
  tuple state takes nothing a law can judge: it is read through the
  edges into that state instead, each landing its projection where the
  [first] edge leads."
  [[_ m :as g]]
  (let [es (graph-edges g)
        outs (group-by :from (filter #(contains? projections (:f %)) es))
        in-order #(filterv (set %) (keys (:states m)))]
    (mapcat (fn [e]
              (if (contains? projections (:f e))
                []
                ;; targets that are each tuples give one edge per
                ;; projection, landing in any of what it takes out
                (cons e (for [[wrap pes] (group-by :f (mapcat #(get outs %) (:tos e)))]
                          (-> e
                              (assoc :tos (in-order (mapcat :tos pes)) :wrap wrap)
                              (dissoc :changes :case :cases :else))))))
            es)))

(defn- says-more?
  "Does refinement r say more than its base?  A refinement that only
  names its base, (refine Member [m {...}] true), says no more than the
  base does: an edge into it is data flow."
  [refs r]
  (and r (or (not (true? (:pred r)))
             (let [b (plain (:base r))] (and (symbol? b) (says-more? refs (get refs b)))))))

(defn- edge-landing
  "Edge e of graph [gname m], with what its laws need of its states:
  :ty and :ref-of of a state, :inv? when it has invariants, whether every
  target is :refined?, whether the edge is a :landing? a law checks, and
  its :model-step."
  [[gname m] refs invs e]
  (let [ty #(get (:states m) %)
        ref-of #(let [t (plain (ty %))] (when (symbol? t) (let [r (get refs t)] (when (says-more? refs r) r))))
        refined? (every? ref-of (:tos e))
        ;; a landing in a state with invariants is checked even
        ;; when the state is a plain type, since edges out of it
        ;; assume them
        inv? #(seq (invariants-of invs gname %))]
    (assoc e :gname gname :m m :invs invs :ty ty :ref-of ref-of :inv? inv?
           :refined? refined?
           :landing? (or refined? (some inv? (:tos e)))
           :model-step (get-in m [:model :steps (:f e)]))))

(defn- callee
  "The fn a call of signed fn f names: f, or for arity n of a multi-arity
  fn, signed as f%n, f itself, which a call of n args sends to that arity."
  [f]
  (or (first (arity/split-name f)) f))

(defn- edge-call
  "The edge's law variables: :v for the state and :avs for its
  arguments, their :binders, and :call, the edge's fn on :call-args."
  [{:keys [from f args pos wrap ty ref-of] :as c}]
  (let [v (or (:var (ref-of from)) 's)
        avs (reduce (fn [acc [i t]]
                      (conj acc (if (fixed-arg? t) (second t) (arg-var t i (set (conj acc v))))))
                    [] (map-indexed vector args))
        binders (vec (concat [v (ty from)]
                             (mapcat (fn [a t] (when-not (fixed-arg? t) [a t])) avs args)))
        call-args (insert-at avs pos v)]
    (assoc c :v v :avs avs :binders binders :call-args call-args
           :call (cond->> (apply list (callee f) call-args) wrap (list wrap)))))

(defn- edge-landings
  "Each target's predicate, of the edge's call: :in, and :in-held with
  the target's invariants; :held-of, the targets that have some; and
  :lands, of a set of targets."
  [{:keys [gname invs tos call ref-of] :as c}]
  (let [;; each target's predicate, of the call itself: the law
        ;; reads as the spec would write it, (ascending? (isort xs)),
        ;; the shape the prover takes apart
        in (fn [t] (if-let [r (ref-of t)]
                     (if-let [d (:spec-ns r)]
                       (list (symbol (str d) (str (:pred-name r))) call)
                       (subst-var (:pred r) (:var r) call))
                     true))
        ;; a landing in t holds t's invariants: (and (Hot? ..) (even? ..))
        in-held (fn [t]
                  (let [ps (for [[b pred] (invariants-of invs gname t)] (subst-var pred b call))]
                    (if (seq ps) (list* 'and (in t) ps) (in t))))]
    (assoc c :in in :in-held in-held
           :held-of (filterv #(seq (invariants-of invs gname %)) tos)
           :lands (fn [ts] (if (next ts) (cons 'or (map in-held ts)) (in-held (first ts)))))))

(defn- edge-pre
  "What the edge's laws hold under: :test, its guard of the call; :held,
  the invariants of the state it leaves and what its fn requires; :pre,
  both; and :under, a law put under :pre."
  [{:keys [gname m invs from f v guard call-args] :as c} contracts]
  (let [test (when guard (guard-of guard call-args))
        ;; the invariants of the state the step leaves hold of it:
        ;; a step keeps an invariant when it holds before it, and
        ;; the start holds each, so every run holds them
        ;; a [state value] start is checked against them; a
        ;; start named by its state alone may be any value of it,
        ;; and a graph with no start any value of any state
        start (:start m)
        entered? (or (vector? start) (and (keyword? start) (not= from start)))
        held (let [hs (for [[b pred] (invariants-of invs gname from)] (subst-var pred b v))]
               (when (and entered? (seq hs)) (if (next hs) (cons 'and hs) (first hs))))
        ;; a step whose fn requires something is only ever taken
        ;; where it holds: each law of the step is under it
        rq (when-let [r (get-in contracts [f :requires])] (guard-of r call-args))
        held (cond (and held rq) (list 'and held rq) rq rq :else held)
        pre (cond (and held test) (list 'and held test) held held :else test)]
    (assoc c :test test :held held :pre pre
           :under (fn [p] (if pre (list '=> pre p) p)))))

(defn- edge-law-names
  "The edge's names: :step-name, :edge with its case, and :sfx; and
  :off-proof, which marks a law of a step the graph says is :tested."
  [{:keys [gname m from f wrap case] :as c}]
  (let [step-name (str gname ":" (name from) ":" f (when wrap (str "." wrap)))
        ;; every edge out of a state, or one step of it, [state fn]
        tested (or (get-in m [:tested [from f]]) (get-in m [:tested from]))]
    (assoc c :step-name step-name
           :edge (str step-name (when case (str "#" case)))
           :sfx (when case (str "#" case))
           :off-proof #(cond-> % tested (assoc :opts {:require :tested :because tested})))))

(defn- edge-landing-laws
  "A landing edge's law that it lands in its targets, and, when they are
  refinements, one per target that the step is taken."
  [{:keys [gname m from f tos landing? refined? binders under lands in pre test held-of
           edge sfx off-proof]}]
  (when landing?
    (cons (off-proof
            {:name (symbol edge) :kind :graph-edge :oid (str "edge." gname "." (name from) "." f sfx)
             :prop (list 'forall binders (under (lands tos)))
             :explain (str "a " f " from " (name from)
                           (when test " that passes its guard")
                           " must land in " (str/join " or " (map name tos))
                           (when (seq held-of)
                             (str ", holding the invariant of "
                                  (str/join " and " (map #(str ":" (name %)) held-of)))))
             :graph gname
             :total true})
          (for [t (when refined? tos)]
            (cond-> {:name (symbol (str edge "->" (name t)))
                     :kind :graph-step
                     :oid (str "step." gname "." (name from) "." f "." (name t))
                     :prop (list 'exists binders (if pre (list 'and pre (in t)) (in t)))
                     :explain (str "the graph says a " f " can take " (name from) " to "
                                   (name t) ", but no generated " (name from) " does")
                     :step-of gname}
              (get-in m [:witnesses [from t]])
              (assoc :witness (get-in m [:witnesses [from t]])))))))

(defn frame-test
  "The test that new is old but for paths, the keys or paths to keys a
  frame lets change: everything else as it was.  It compares with
  writ.spec/same, as = does but with a NaN the same as itself: a NaN
  passed on untouched is as it was, and an open record may hold one under
  a key it does not name, where = would find the record changed."
  [paths new old]
  (if (every? keyword? paths)
    (list 'writ.spec/same (list* 'dissoc new paths) (list* 'dissoc old paths))
    (list 'writ.spec/same (list 'writ.spec/without new paths) (list 'writ.spec/without old paths))))

(defn- edge-frame-laws
  "A frame: the keys the step may change, and every other key, named by
  the record or not, as it was."
  [{:keys [gname from f changes avs binders under call v edge sfx off-proof]}]
  (when (seq changes)
    (let [;; (arg i), the step's i-th argument after the state
          at (fn [x] (if (and (seq? x) (= 'arg (first x))) (nth avs (dec (second x))) x))
          paths (mapv #(if (vector? %) (mapv at %) %) changes)]
      [(off-proof
         {:name (symbol (str edge ":frame"))
          :kind :graph-edge
          :oid (str "frame." gname "." (name from) "." f sfx)
          :prop (list 'forall binders
                      (under (frame-test paths call v)))
          :explain (str "a " f " from " (name from) " may change only "
                        (str/join ", " (map pr-str changes))
                        ", and must keep everything else as it was")
          :graph gname})])))

(defn- edge-model-laws
  "The step does to the model what the model's own step does."
  [{:keys [gname m from f model-step avs binders under call v edge sfx off-proof]}]
  (when model-step
    (let [view (get-in m [:model :view])]
      [(off-proof
         {:name (symbol (str edge ":model"))
          :kind :graph-edge
          :oid (str "model." gname "." (name from) "." f sfx)
          :prop (list 'forall binders
                      (under (list '= (list view call) (list* model-step (list view v) avs))))
          :explain (str "a " f " from " (name from) " must do to its " view " what "
                        model-step " does")
          :graph gname})])))

(defn- edge-case-laws
  "A step of cases: once, that where no case holds it is refused, and
  that no two cases hold at once."
  [{:keys [gname from f case cases call-args binders call v held step-name off-proof]}]
  (when (= 1 case)
    (let [tests (mapv #(guard-of (:guard %) call-args) cases)
          pairs (for [i (range (count tests)) j (range (inc i) (count tests))] [i j])]
      (cons (off-proof
              {:name (symbol (str step-name ":refused"))
               :kind :graph-edge
               :oid (str "refused." gname "." (name from) "." f)
               ;; some case holds, or the state is kept: an
               ;; implication from "no case holds" starves
               ;; when the cases cover every input
               :prop (list 'forall binders
                           (let [p (list 'or (cons 'or tests) (list '= call v))]
                             (if held (list '=> held p) p)))
               :explain (str "when none of its cases holds, a " f " from " (name from)
                             " must leave it as it was")
               :graph gname
               :total true})
            (for [[i j] pairs]
              {:name (symbol (str step-name ":cases" (when (next pairs) (str "." (inc i) "." (inc j)))))
               :kind :graph-guard
               :oid (str "cases." gname "." (name from) "." f "." (inc i) "." (inc j))
               :prop (list 'forall binders
                           (let [p (list 'not (list 'and (nth tests i) (nth tests j)))]
                             (if held (list '=> held p) p)))
               :explain (str "cases " (inc i) " and " (inc j) " of " f " from " (name from)
                             " both hold: a step is in one case at most, or which it takes is"
                             " left to the code")
               ;; about the spec's guards, not the code
               :graph gname :guard-law true})))))

(defn- edge-refused-laws
  "A guarded edge's law that where its guard fails the state is kept or
  lands in the :else state."
  [{:keys [gname from f else by own-when case binders held test call v in-held ref-of inv?
           edge off-proof]}]
  (when (and (nil? case) (or (= :keep else) (ref-of else) (inv? else)))
    [(off-proof
       {:name (symbol (str edge ":refused"))
        :kind :graph-edge
        :oid (str "refused." gname "." (name from) "." f)
        :prop (list 'forall binders
                    (list '=> (if held (list 'and held (list 'not test)) (list 'not test))
                          (if (= :keep else) (list '= call v) (in-held else))))
        :explain (str (if by
                        (str "taken by anyone but " (str/join " or " (sort-by str by))
                             (when own-when ", or when its guard fails")
                             ",")
                        "when its guard fails,")
                      " a " f " from " (name from)
                      (if (= :keep else)
                        " must leave it as it was"
                        (str " must land in " (name else))))
        :graph gname
        :total true})]))

(defn- edge-guard-laws
  "A guarded edge's laws: the refusal, that some value passes the guard,
  and, for a test that is an `and`, one per clause that it fails while
  the others hold.  A projection's edge lands what its edge lands; the
  guard is that edge's, and said there."
  [{:keys [gname from f guard wrap binders test edge sfx] :as c}]
  (when (and guard (not wrap))
    (concat
      (edge-refused-laws c)
      [{:name (symbol (str edge ":when"))
        :kind :graph-guard
        :oid (str "guard." gname "." (name from) "." f sfx)
        :prop (list 'exists binders test)
        :explain (str "the guard of " f " from " (name from) " never holds: no generated "
                      (name from) " and arguments pass it, so the step can never be taken")
        :step-of gname :guard-law true}]
      (let [cs (guard-clauses test)]
        (for [[i c] (map-indexed vector cs)]
          {:name (symbol (str edge ":when." (inc i)))
           :kind :graph-guard
           :oid (str "guard." gname "." (name from) "." f sfx "." (inc i))
           :prop (list 'exists binders
                       (list* 'and (list 'not c) (concat (take i cs) (drop (inc i) cs))))
           :explain (str "clause " (pr-str (nth (guard-clauses (nth guard 2)) i))
                         " of the guard of " f " from " (name from)
                         " never fails on its own: whenever the other clauses hold,"
                         " so does it, and it rules out nothing they do not")
           :step-of gname :guard-law true})))))

(defn graph-obligations
  "Laws for each edge whose targets are refinements.  One says every value
  of its state goes, by the edge's fn, to a value of one of its targets,
  holding every invariant of the state it lands in.  One per target says
  the step is taken: some value of the state, and some arguments, land
  there.  Without those the graph only bounds the code, and code that
  never leaves its state keeps every bound.  An edge into plain types
  needs no law; the signatures and the static check keep it.

  A guarded edge, {:to #{...} :when (fn [state arg ...] test) :else s},
  is taken only when its test holds: the landing law and each step are
  under the test.  Where it fails the step is refused, and a law says so:
  the state is left as it was (:else :keep, the default) or lands in the
  :else state.  One more law says some value passes the guard, and, for a
  test that is an `and`, one per clause says it fails while the others
  hold, so each clause rules out something of its own."
  ([g refs invs] (graph-obligations g refs invs nil))
  ([g refs invs contracts]
   (vec (for [e (obligation-edges g)
              :let [c (edge-landing g refs invs e)]
              :when (or (:landing? c) (:guard c) (seq (:changes c)) (:model-step c))
              :let [c (-> c edge-call edge-landings (edge-pre contracts) edge-law-names)]
              law (concat (edge-landing-laws c)
                          (edge-frame-laws c)
                          (edge-model-laws c)
                          (edge-case-laws c)
                          (edge-guard-laws c))]
          law))))

(defn ensures-laws
  "A law per ann with :ensures, `f:ensures`: on arguments of f's parameter
  types that meet its :requires, what f returns meets :ensures."
  [e]
  (vec (for [[f {:keys [requires ensures]}] (sort-by (comp str key) (:contracts e))
             :when ensures
             :let [{:keys [params]} (get (:anns e) f)
                   ;; the contract's own names for the arguments, as it wrote them
                   avs (let [own (vec (butlast (second ensures)))]
                         (if (and (every? symbol? own) (apply distinct? nil own)
                                  (not-any? #{'_ '&} own) (= (count own) (count params)))
                           own
                           (reduce (fn [acc [i t]] (conj acc (arg-var t i (set acc)))) [] (map-indexed vector params))))
                   ;; a contract on arity n of f, keyed f%n, calls f with n args
                   call (apply list (callee f) avs)
                   post (guard-of ensures (conj avs call))
                   pre (when requires (guard-of requires avs))]]
         {:name (symbol (str f ":ensures"))
          :kind :ensures
          :oid (str "ensures." f)
          :prop (list 'forall (vec (interleave avs params)) (if pre (list '=> pre post) post))
          :explain (str "what `" f "` returns must meet its :ensures, " (pr-str (nth ensures 2)))})))

(defn- partial-fns
  "The fns some law of e says throw, with throws? of a call of them: their
  laws say where, so they are partial by design."
  [e]
  (set (for [{:keys [prop]} (:laws e)
             x (tree-seq coll? seq prop)
             :when (and (seq? x) (= 'throws? (first x)) (seq? (second x)))
             :let [f (first (second x))]
             :when (symbol? f)]
         f)))

(declare guard)

(defn- clauses-fit
  "The form saying arguments avs fit one of the ann clauses cls of a fn
  of several anns, or nil when every argument does: the fn's joined
  parameter types admit combinations no one clause takes."
  [cls avs refs]
  (let [fits (for [c cls]
               (let [gs (keep (fn [[t x]] (guard t x refs nil)) (map vector (:params c) avs))]
                 (if (next gs) (cons 'and gs) (or (first gs) true))))]
    (when (not-any? true? fits)
      (cons 'or fits))))

(defn- domain-of
  "The hypothesis of f's totality law over arguments avs: that they fit
  one of its ann clauses, and meet its :requires.  nil when its types
  say it all."
  [e f clauses avs refs]
  (let [fit (when (seq clauses) (clauses-fit clauses avs @refs))
        req (when-let [r (get-in e [:contracts f :requires])] (guard-of r avs))]
    (if (and fit req) (list 'and fit req) (or fit req))))

(defn total-laws
  "A law per signed fn of the target, `f:total`: on arguments of f's
  parameter types that meet its :requires, f returns without throwing.
  Proving a law proves its terms return only where they do, so this is
  what says they do; a fn a law says throws is left out.  A fn of
  several anns need only return on the arguments one of them takes."
  [e]
  (let [partial (partial-fns e)
        refs (delay (refines-of e))]
    (vec (for [[f {:keys [params clauses]}] (sort-by (comp str key) (:anns e))
               ;; arity n of a multi-arity fn, signed as f%n, is f called with n args
               :let [base (callee f)
                     v (some-> (:target e) find-ns (ns-resolve base))]
               :when (and (symbol? f) (nil? (namespace f)) (vector? params)
                          ;; a wait step's ann types what it holds; it has no fn
                          (not (env/wait-step? e f))
                          (not (contains? partial f)) (not (contains? partial base))
                          ;; a private helper is no law's to call: its
                          ;; callers' totality covers what it is given
                          (not (some-> v meta :private)))
               :let [;; the code's own names for its parameters, when it has
                     ;; them and they are plain, so a counterexample reads as
                     ;; the fn does
                     own (some-> v meta :arglists)
                     own (if (= base f)
                           (when (= 1 (count own)) (first own))
                           (first (filter #(= (count params) (count %)) own)))
                     avs (if (and (vector? own) (= (count own) (count params))
                                  (every? symbol? own) (not-any? #{'& '_} own)
                                  (apply distinct? nil own)
                                  (not-any? #(contains? (ns-publics 'clojure.core) %) own))
                           own
                           (reduce (fn [acc [i t]] (conj acc (arg-var t i (set acc))))
                                   [] (map-indexed vector params)))
                     call (apply list base avs)
                     post (list 'or call true)
                     pre (domain-of e f clauses avs refs)]]
           {:name (symbol (str f ":total"))
            :kind :totality
            :oid (str "total." f)
            :fn f
            :prop (if (seq avs)
                    (list 'forall (vec (interleave avs params)) (if pre (list '=> pre post) post))
                    post)
            :explain (str "`" f "` must return, without throwing, on every input its ann admits")
            :total true
            :totality true}))))

(defn- fits?
  "Does a value of type `a` fit where type `b` is expected?"
  [a b]
  (or (= a b) (and (= 'Nat a) (= 'Int b)) (= 'Any b)))

(defn- same-type-errors
  "States of one plain type: a value of one is a value of the other, so an
  edge between them checks the type and nothing else, and the names say
  more than the graph does."
  [[gname m] refs]
  (let [;; an alias, (refine Unsorted (List Nat)), is its base type
        said (fn said [t] (let [t (plain t), r (when (symbol? t) (get refs t))]
                            (if (and r (true? (:pred r)) (not (:brand r))) (said (:base r)) t)))
        refined? #(let [t (said %)] (and (symbol? t) (contains? refs t)))]
    (for [[t ss] (group-by (comp said val) (:states m))
          :when (and (next ss) (not (refined? t)))
          :let [ss (sort (map key ss))]]
      (str "graph `" gname "`: " (str/join " and " (map pr-str ss)) " are both " (pr-str t)
           ", so nothing tells them apart and a step between them checks only the type;"
           " make each a refinement that says what sets it apart"))))

(defn without
  "m with each of paths taken out: a key, or a path to an entry, which is
  left out of the map that holds it.  What a frame compares."
  [m paths]
  (reduce (fn [m p]
            (cond
              (keyword? p) (dissoc m p)
              (= 1 (count p)) (dissoc m (first p))
              (map? (get-in m (pop p))) (update-in m (pop p) dissoc (peek p))
              :else m))
          m paths))

(defn- frame-key-errors
  "Each :changes edge against its state: it needs a record, with every
  key the frame names."
  [[gname m :as g] base]
  (for [{:keys [from key changes]} (graph-edges g)
        :when (seq changes)
        :let [t (base (get (:states m) from))
              edge (str "graph `" gname "`: the edge " (pr-str from) " " (pr-str key))]
        err (if (kind/record-type? t)
              (for [c changes :let [k (if (vector? c) (first c) c)] :when (not (contains? t k))]
                (str edge ": :changes names " k ", which the record of " (pr-str from)
                     " does not have; name only its keys"))
              [(str edge ": :changes needs a record state, but " (pr-str from) " is a " (pr-str t)
                    "; a frame names the keys a step may change")])]
    err))

(defn- edge-fit-errors
  "A signed edge's targets, state and arguments against its fn's ann, whose
  params ps lead with the state's."
  [{:keys [refs base ty]} {:keys [from f args tos edge ps sig]}]
  (concat
    (let [refined? #(let [t (plain (ty %)), r (when (symbol? t) (get refs t))]
                      (and r (or (:brand r) (not (true? (:pred r))))))]
      (when (some refined? tos)
        (for [t tos :when (not (refined? t))]
          (str edge " lands in " (pr-str t) ", a plain " (pr-str (base (ty t)))
               ", beside refined states, so every result is in it and the edge"
               " says nothing about where `" f "` goes; make " (pr-str t)
               " a refinement"))))
    (when-not (fits? (base (ty from)) (first ps))
      [(str edge " passes `" f "` a " (pr-str (base (ty from)))
            ", but its ann takes " (pr-str (first ps)))])
    (for [[a p] (map vector args (rest ps))
          :when (not (fixed-arg? a))
          :let [a (base a)]
          :when (not (fits? a p))]
      (str edge " passes `" f "` a " (pr-str a) ", but its ann takes " (pr-str p)))
    (for [t tos :when (not (fits? (base (:ret sig)) (base (ty t))))]
      (str edge " " (pr-str t) " expects a " (pr-str (base (ty t)))
           ", but `" f "` returns " (pr-str (base (:ret sig))) " by its ann"))))

(defn- edge-type-errors
  "One edge's fn against the types of its states: a projection of a
  Tuple state, or a fn with an ann that takes the state and returns the
  targets'."
  [{:keys [anns base ty] :as tc} {:keys [from f args pos key else] tos :tos}]
  (let [tos (cond-> tos (and else (not= :keep else) (not-any? #{else} tos)) (conj else))
        proj (get projections f)
        tup (let [t (base (ty from))] (when (and (seq? t) (= 'Tuple (first t))) (vec (rest t))))
        sig (if proj
              (when tup {:params [(base (ty from))] :ret (get tup (proj (count tup)))})
              (get anns f))
        edge (str "the edge " (pr-str from) " -" (pr-str key) "->")
        ps (let [ps (mapv base (:params sig))]
             (if (< pos (count ps))
               (into [(nth ps pos)] (concat (take pos ps) (drop (inc pos) ps)))
               ps))]
    (cond
      (and proj (nil? tup))
      [(str edge " takes `" f "` of " (pr-str from) ", which is a " (pr-str (ty from))
            ", not a Tuple")]
      proj
      (for [t tos :when (not (fits? (base (:ret sig)) (base (ty t))))]
        (str edge " " (pr-str t) " expects a " (pr-str (base (ty t))) ", but `" f "` of "
             (pr-str from) " gives a " (pr-str (base (:ret sig)))))
      (nil? sig) [(str edge " uses `" f "`, which has no ann")]
      (not= (count ps) (inc (count args)))
      [(str edge " calls `" f "` with " (inc (count args)) " argument(s), but its ann takes "
            (count ps))]
      :else
      (edge-fit-errors tc {:from from :f f :args args :tos tos :edge edge :ps ps :sig sig}))))

(defn graph-flow-errors
  "Each edge's fn must take its state's type, and return its targets'."
  [[gname m :as g] anns refs]
  (let [base #(plain (erase % refs))
        ty #(get (:states m) %)
        tc {:anns anns :refs refs :base base :ty ty}]
    (vec (concat (same-type-errors g refs)
                 (frame-key-errors g base)
                 (for [e (graph-edges g)
                       err (edge-type-errors tc e)]
                   (str "graph `" gname "`: " err))))))

(defn- graph-reach-errors
  "States the start cannot reach, and states it reaches from which no
  :final state can be."
  [m edges start from-start]
  (concat
    (when start
      (for [s (keys (:states m)) :when (not (contains? from-start s))]
        (str (pr-str s) " cannot be reached from the start " (pr-str start))))
    (when (and start (seq (:final m)))
      (for [s (keys (:states m))
            :when (and (contains? from-start s) (not-any? (reachable edges s) (:final m)))]
        (no-final-error edges s)))))

(defn- graph-order-errors
  "The graph's :never and :before rules, each broken by a path."
  [m edges start]
  (concat
    (for [[a b] (:never m) :let [p (find-path edges a b nil)] :when p]
      (str (pr-str a) " must never lead to " (pr-str b) ", but it does: " (show-path p)))
    (for [[a b] (:before m)
          :let [p (when (and start (not= start a)) (find-path edges start b a))]
          :when p]
      (str (pr-str b) " must be reached only through " (pr-str a) ", but "
           (show-path p) " avoids it"))))

(defn- graph-dead-end-errors
  "States reached from the start that cannot be left and are not final."
  [m edges from-start]
  (let [finals (set (:final m))
        out (fn [s] (some #(= s (nth % 0)) edges))]
    (for [s (keys (:states m))
          :when (and (contains? from-start s) (not (finals s)) (not (out s)))]
      (str (pr-str s) " cannot be left and is not final"))))

(defn graph-rule-errors
  "The graph's own rules, over its edges: reachability from :start, a
  :final state from every state reached, :never and :before."
  [[_ m :as g]]
  (let [edges (vec (for [{:keys [from key tos]} (graph-edges g), t tos]
                     [from key t]))
        st (:start m)
        start (if (vector? st) (first st) st)
        from-start (when start (reachable edges start))]
    (vec (concat
           (graph-reach-errors m edges start from-start)
           (graph-order-errors m edges start)
           (graph-dead-end-errors m edges from-start)))))

(defn- invariant-check
  "A fn of one value that returns the first invariant of state `s` it
  breaks, or nil when it holds them all.  A predicate that throws is
  broken."
  [invs g s spec-ns qualify-form]
  (let [fs (vec (for [[b pred] (invariants-of invs g s)]
                  [pred (eval-in spec-ns (list 'fn [b] (qualify-form pred)))]))]
    (fn [v]
      (some (fn [[pred f]] (when-not (try (f v) (catch Throwable _ false)) pred)) fs))))

(defn graph-start-errors
  "A [state value] start: the value, run once, must be in its state and
  hold its invariants."
  [[gname m :as g] spec-ns tenv qualify-form invs]
  (let [st (:start m)]
    (when (vector? st)
      (let [[s expr] st
            expr (qualify-form expr)
            t (get (:states m) s)
            v (try {:ok (eval-in spec-ns expr)}
                   (catch Throwable ex {:thrown (ex-message ex)}))]
        (cond
          (:thrown v) [(str "graph `" gname "`: the start " (pr-str expr) " throws: " (:thrown v))]
          (not (conforms? t (:ok v) tenv))
          [(str "graph `" gname "`: the start " (pr-str (:ok v)) " is not a " (pr-str t)
                ", the type of " (pr-str s))]
          :else
          (when-let [pred ((invariant-check invs gname s spec-ns qualify-form) (:ok v))]
            [(str "graph `" gname "`: the start " (pr-str (:ok v)) " breaks the invariant of "
                  (pr-str s) ": " (pr-str pred))]))))))

(def default-depth 20)

(def guard-draws
  "How many plain draws a run makes for a guarded step before it draws
  from the state's own integers; it makes twice as many of those."
  4)

(defn- run-draw-arg
  "One argument of type t for a run's step, drawn with seed sd: an edge's
  fixed value as is, else a generated value, quoted.  From draw
  guard-draws on, an integer is first sought in pool."
  [tenv pool t sd i]
  (if (fixed-arg? t)
    (second t)
    (list 'quote
          (let [g (type->gen t tenv)
                x (when (and (>= i guard-draws) (seq pool)
                             (contains? '#{Nat Int} (plain t)))
                    (gen/generate (gen/elements pool) 30 sd))]
            (if (and (some? x) (conforms? t x tenv)) x (gen/generate g 30 sd))))))

(defn- run-draw
  "Draw i of the arguments args of a step from state value v, at seed r:
  its pool is v's own integers and their neighbours."
  [tenv v args r i]
  (let [pool (vec (distinct (mapcat (fn [n] [n (inc n) (dec n)])
                                    (filter integer? (tree-seq coll? seq v)))))]
    (vec (map-indexed (fn [j t] (run-draw-arg tenv pool t (+ r j 1 (* 104729 i)) i))
                      args))))

(defn- run-eval
  "form, evaluated in the spec's namespace."
  [spec-ns form]
  (eval-in spec-ns form))

(defn- run-guard-holds?
  "Does guard hold of a call with call-args?  A guard that throws does not."
  [{:keys [spec-ns qualify-form]} guard call-args]
  (try (boolean (run-eval spec-ns (qualify-form (guard-of guard call-args))))
       (catch Throwable _ false)))

(defn- run-call-edge
  "Call edge e's fn on state value v with drawn arguments, at seed r:
  {:v result}, with :passes on a guarded edge and :case-tos on a step of
  cases, or {:thrown msg}.  A searching step looks for arguments its
  guard takes."
  [{:keys [spec-ns tenv qualify-form] :as rc} v {:keys [f args pos guard cases]} r search?]
  (let [call-args (fn [avs] (insert-at avs pos (list 'quote v)))
        passes? #(run-guard-holds? rc guard (call-args %))
        ;; every other step takes its first draw, so a
        ;; run still meets the guard's refusals
        avs (if (and guard (or search? (odd? r)))
              (let [tries (map #(run-draw tenv v args r %) (range (* 3 guard-draws)))]
                (or (first (filter passes? tries)) (first tries)))
              (run-draw tenv v args r 0))
        call (qualify-form (apply list (callee f) (call-args avs)))]
    (try (cond-> {:v (run-eval spec-ns call)}
           guard (assoc :passes (passes? avs))
           ;; a step of cases: the targets of whichever case holds
           cases (assoc :case-tos
                        (some (fn [c] (when (run-guard-holds? rc (:guard c) (call-args avs))
                                        (:tos c)))
                              cases)))
         (catch Throwable ex {:thrown (ex-message ex)}))))

(defn- run-steps-to
  "A memoized fn of state s: how many steps each state is from s, by the
  graph's edges, grouped by the state they leave."
  [edges]
  (let [preds (reduce (fn [m [from es]] (reduce #(update %1 %2 (fnil conj #{}) from) m (mapcat :tos es)))
                      {} edges)]
    (memoize
      (fn [s]
        (loop [d {s 0}, frontier [s], k 1]
          (let [nxt (distinct (remove d (mapcat preds frontier)))]
            (if (empty? nxt)
              d
              (recur (into d (map #(vector % k) nxt)) nxt (inc k)))))))))

(defn- run-context
  "What every run of graph g shares: its edges by the state they leave,
  each state's invariant check, the start value (::none when it throws),
  the count of each step's refusals, and the rest of graph-runs' args."
  [[gname m :as g] spec-ns tenv invs qualify-form seed]
  (let [depth (or (:depth m) default-depth)
        edges (group-by :from (graph-edges g))
        checks (into {} (for [s (keys (:states m))]
                          [s (invariant-check invs gname s spec-ns qualify-form)]))
        start-v (try (run-eval spec-ns (qualify-form (second (:start m))))
                     (catch Throwable _ :writ.spec/none))]
    {:m m :st (:start m) :spec-ns spec-ns :tenv tenv :qualify-form qualify-form :seed seed
     :depth depth :edges edges :checks checks :start-v start-v
     ;; a guard compares an argument with the state, most often: a
     ;; payment with the order's total.  On a searching step a draw it
     ;; refuses is tried again, then with the state's own integers and
     ;; their neighbours, so a run gets past a guard a random value
     ;; rarely meets.  Each step's refusal is counted, by edge
     :refusals (atom {})
     ;; how many steps each state is from s, by the graph's edges
     :steps-to (run-steps-to edges)}))

(defn- run-edges
  "The edges out of state a run may take: on a run toward a state, those
  that bring it closer when there are any."
  [{:keys [edges steps-to]} state toward]
  (let [es (get edges state)]
    (if-let [d (some-> toward steps-to)]
      (or (seq (filter (fn [e] (some #(< (get d % ##Inf) (get d state ##Inf)) (:tos e))) es))
          es)
      es)))

(defn- run-step
  "A run's step from state, at value v, by edge e at seed r: {:land s :v
  nv} to go on, or {:reason why} where the landing breaks the graph."
  [{:keys [m tenv refusals checks] :as rc} state v e r toward]
  (let [{:keys [tos guard else]} e
        {nv :v thrown :thrown passes :passes case-tos :case-tos} (run-call-edge rc v e r (boolean toward))
        ;; a case refused is no refusal when another case holds
        refused (and guard (not passes) (not case-tos))
        tos (if (and guard (not passes) case-tos) case-tos tos)
        _ (when guard
            (swap! refusals update [state (:f e)]
                   (fnil #(update % (if refused :refused :passed) inc)
                         {:refused 0 :passed 0})))
        tos (if refused (if (= :keep else) [state] [else]) tos)
        conforms (fn [s v] (try (conforms? (get (:states m) s) v tenv) (catch Throwable _ false)))
        land (first (filter #(conforms % nv) tos))]
    (cond
      thrown {:reason (str "a " (:f e) " from " (pr-str state) " at " (pr-str v)
                           " throws: " thrown)}
      (and refused (= :keep else) (not= v nv))
      {:reason (str "a " (:f e) " takes " (pr-str v) " to " (pr-str nv)
                    ", though its guard fails there and it must leave it as it was")}
      (nil? land)
      {:reason (str "a " (:f e) " takes " (pr-str v) " to " (pr-str nv)
                    ", which is in none of " (str/join ", " (map pr-str tos)))}
      :else
      (if-let [pred ((checks land) nv)]
        {:reason (str "a " (:f e) " takes " (pr-str v) " to " (pr-str nv) ", which breaks"
                      " the invariant of " (pr-str land) ": " (pr-str pred))}
        {:land land :v nv}))))

(defn- graph-run
  "Run i through the graph from its start.  A run toward a state takes,
  at each step, an edge that brings it closer when there is one, and
  looks for arguments its guard takes.  {:path path}, or with :value
  and :reason where it fails."
  [{:keys [st start-v depth seed] :as rc} i toward]
  (loop [state (first st), v start-v, path [(first st)], k 0]
    (let [es (run-edges rc state toward)]
      (if (or (empty? es) (= k depth) (and toward (= state toward)))
        {:path path}
        (let [r (+ (or seed 0) (* 7919 i) (* 31 k))
              e (nth es (gen/generate (gen/choose 0 (dec (count es))) 30 r))
              {:keys [land reason] nv :v} (run-step rc state v e r toward)]
          (if reason
            {:path path :value v :reason reason}
            (recur land nv (conj path land) (inc k))))))))

(defn- runs-toward-finals
  "For each final state no run of rs reached, runs toward it, until one
  gets there."
  [rc n finals rs]
  (let [missed (remove (set (mapcat :path rs)) finals)]
    (doall (mapcat (fn [f]
                     (let [ts (map #(graph-run rc (+ n %) f) (range n))]
                       (concat (take-while #(not (some #{f} (:path %))) ts)
                               (take 1 (drop-while #(not (some #{f} (:path %))) ts)))))
                   missed))))

(defn graph-runs
  "Walk :runs runs through the graph's real steps.  Each starts at the
  :start value and takes up to :depth steps (default 20): at each, an
  edge out of the current state, chosen by the seed, is called with
  generated arguments.  A run stops early at a state with no edges out.
  Each landing must be a state the edge allows and hold that state's
  invariants.  Returns {:failures [...] :visited #{state ...}}: a failure
  carries the path walked, the value it was at and the reason."
  [[gname m :as g] spec-ns tenv invs qualify-form seed]
  (when-let [n (:runs m)]
    (when-not (vector? (:start m))
      (fail! "graph `" gname "`: :runs needs a :start of [state value] to walk from"))
    (let [rc (run-context g spec-ns tenv invs qualify-form seed)]
      (if (= :writ.spec/none (:start-v rc))
        {:failures [] :visited #{}}
        (let [rs (doall (map #(graph-run rc % nil) (range n)))
              ;; a final state no run happened to reach: runs toward it,
              ;; until one gets there
              rs (concat rs (runs-toward-finals rc n (:final m) rs))]
          {:failures (vec (distinct (filter :reason rs)))
           :visited (set (mapcat :path rs))
           :refusals @(:refusals rc)})))))

(defn vacuous-invariants
  "Invariants the state's own type already says: the prover shows them
  from the refinement alone, without the code, so they constrain
  nothing a landing in the state does not already."
  [[gname m] invs refs data-tenv]
  (vec (for [[g st [b] pred at] invs
             :when (and (= gname g) (contains? (:states m) st))
             :let [t (get (:states m) st)
                   r (let [p (plain t)] (when (symbol? p) (get refs p)))
                   prop (if r
                          (list 'forall [b (:base r)]
                                (list '=> (subst-var (:pred r) (:var r) b) pred))
                          (list 'forall [b t] pred))]
             :when (try (try-prove (desugar prop) data-tenv #{} #{}) (catch Throwable _ false))]
         (str "`(at " (or at t) " ...)` is vacuous: " (pr-str t) " already says " (pr-str pred)
              ", so it holds of the state whatever the code does. State what a landing in "
              (pr-str st) " must keep that its type does not."))))

(defn invariant-errors
  "Each `at` of a type names a state of the graph."
  [[gname m] invs]
  (vec (keep (fn [[g state _ _ at]]
               (when (and (= gname g) (not (contains? (:states m) state)))
                 (str "`(at " (or at state) " ...)` names no state of graph `" g "`")))
             invs)))

(defn- state-id [s]
  (let [id (-> (str/join "_" (map #(if (keyword? %) (name %) (str %)) (flatten [s])))
               (str/replace #"[^A-Za-z0-9_]" "_"))]
    (if (contains? #{"end" "state" "note"} id) (str id "_") id)))

(defn- state-diagram [{:keys [start transitions final]}]
  (str "stateDiagram-v2"
       "\n  [*] --> " (state-id start)
       (apply str (for [[s ev t] (table-edges transitions)]
                    (str "\n  " (state-id s) " --> " (state-id t) " : " (state-id ev))))
       (apply str (for [s final] (str "\n  " (state-id s) " --> [*]")))))

(defn- graph-diagram [[_ m :as g]]
  (let [st (:start m)
        start (if (vector? st) (first st) st)]
    (str "stateDiagram-v2"
         (apply str (for [[s t] (:states m)]
                      (str "\n  " (state-id s) " : " (name s) ", a " (pr-str t))))
         (when start (str "\n  [*] --> " (state-id start)))
         (apply str (for [{:keys [from key tos]} (graph-edges g), t tos]
                      (str "\n  " (state-id from) " --> " (state-id t) " : "
                           (str/join " " (map str key)))))
         (apply str (for [s (:final m)] (str "\n  " (state-id s) " --> [*]"))))))

(defn- mermaid-id [s]
  (let [id (-> (str s) (str/replace "?" "_Q") (str/replace "!" "_B")
               (str/replace #"[^A-Za-z0-9_]" "_"))]
    (if (contains? #{"end" "graph" "subgraph" "flowchart"} id) (str id "_") id)))

(defn mermaid
  "A mermaid flowchart of a call graph.  Given a namespace, its own call
  graph.  Given a spec namespace, its target's (or opts :target's), with
  the spec's `calls` laid over it: a call the spec does not list is a
  dotted edge marked `not in spec`, and a call it lists that the code does
  not make is an edge marked `missing`.  opts :graph draws that graph of
  the spec, of types or of values, as a mermaid stateDiagram-v2."
  ([ns-sym] (mermaid ns-sym {}))
  ([ns-sym opts]
   (require ns-sym)
   (cond
     (:graph opts)
     (let [e (get @registry ns-sym)
           by-name #(first (filter (fn [g] (= (:graph opts) (first g))) %))]
       ;; a graph of values is named in the spec; the graph of types the
       ;; anns make may take the same name, its target's, unasked
       (if-let [m (by-name (:machines e))]
         (state-diagram (second m))
         (graph-diagram (or (by-name (:graphs e))
                            (fail! "`" ns-sym "` has no graph `" (:graph opts) "`")))))

     :else
   (let [e (get @registry ns-sym)
         target (if e (or (:target opts) (:target e)) ns-sym)
         graph (call-graph target)
         declared (into {} (map (fn [[f gs]] [f (set gs)])) (when e (:calls e)))
         edges (concat
                 (for [[f gs] (sort-by (comp str key) graph), g (sort-by str gs)]
                   (if (and (contains? declared f) (not (contains? (declared f) g)))
                     [f "-.->|not in spec|" g]
                     [f "-->" g]))
                 (for [[f gs] (sort-by (comp str key) declared)
                       g (sort-by str gs)
                       :when (and (contains? graph f) (not (contains? (get graph f) g)))]
                   [f "--x|missing|" g]))
         nodes (sort-by str (distinct (concat (keys graph) (mapcat (fn [[f _ g]] [f g]) edges))))]
     (str "flowchart LR"
          (apply str (for [n nodes] (str "\n  " (mermaid-id n) "[\"" n "\"]")))
          (apply str (for [[f arrow g] edges]
                       (str "\n  " (mermaid-id f) " " arrow " " (mermaid-id g)))))))))

(defn- guard-all
  "The form saying each of the values coll gives, el standing for one,
  meets guard g of el, or nil when g is nil."
  [el g coll]
  (when g (list 'every? (list 'fn [el] g) coll)))

(defn- conj-guards [gs]
  (let [gs (vec (remove nil? gs))]
    (when (seq gs) (if (next gs) (cons 'and gs) (first gs)))))

(defn- bound-name
  "A name for the parts of x a guard binds, with suffix sfx."
  [x sfx]
  (symbol (str (if (seq? x) "x" x) sfx)))

(defn- refined-guard
  "guard of x of refinement r: its base's, and its own predicate."
  [r x g spec-ns]
  (let [gb (g (:base r) x)
        ;; a refinement that only names its base guards nothing of its own;
        ;; a record's, that the value is one, is the runtime's to check:
        ;; the prover reads a record as its fields, and a law proved
        ;; with no such hypothesis holds with it
        d (or (:spec-ns r) spec-ns)
        ;; with no namespace to name the predicate in, its own test
        p (when-not (or (true? (:pred r)) (:record r))
            (if d
              (list (symbol (str d) (str (:pred-name r))) x)
              (subst-var (:pred r) (:var r) x)))]
    (conj-guards [gb p])))

(defn- applied-guard
  "guard of x of a type applied to arguments, (h a ...), with g the
  guard of a part: a choice of types guards nothing."
  [[h & as :as t] x g]
  (case (when (symbol? h) h)
    Tuple (conj-guards (map-indexed (fn [i ct] (g ct (list 'nth x i))) as))
    Opt (when (= 1 (count as))
          (when-let [gv (g (first as) x)] (list 'or (list 'nil? x) gv)))
    (List Vec Set) (when (= 1 (count as))
                     (let [el (bound-name x "-el")] (guard-all el (g (first as) el) x)))
    Map (when (= 2 (count as))
          (let [k (bound-name x "-k") v (bound-name x "-v")]
            (conj-guards [(guard-all k (g (first as) k) (list 'keys x))
                          (guard-all v (g (second as) v) (list 'vals x))])))
    nil))

(defn guard
  "The form saying value `x` meets the refinements inside type `t`, or
  nil when `t` has none.  A refinement's predicate is called in
  spec-ns, or with spec-ns nil written out in place.  Only what writ's
  check of the type says of a value of it (prop/conforms?) is guarded: a
  record's fields, nil or absent where (Opt T); an Opt's value unless nil;
  each element, key and value of a collection; and not a choice of types,
  whose value need meet one alone."
  [t x refs spec-ns]
  (let [t (plain t)
        g #(guard %1 %2 refs spec-ns)]
    (cond
      (and (symbol? t) (contains? refs t)) (refined-guard (get refs t) x g spec-ns)
      ;; a field absent reads nil, which an (Opt T) field's guard allows
      (map? t) (conj-guards (map (fn [[k ft]] (g ft (list 'get x k))) (sort-by (comp str key) t)))
      (seq? t) (applied-guard t x g)
      :else nil)))
