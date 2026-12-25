(ns writ.spec.behaviour-route
  "The laws a behaviour spec's routing leaves to them, and the forms they
  are made of.

  route-laws: where a driver's tests do not decide a step's outcome, that
  on every input taking the path the result is not in an outcome whose
  edge the path does not take.  passes-laws: where `passes` gives an
  edge a fn, that what the driver hands on along it is what the fn makes
  of the step's value (on an edge into a join, the value it hands the
  join for that step).  Both range over the driver's input, :in, and name
  the target's fns and the spec's predicates only."
  (:require [clojure.walk :as walk]
            [writ.spec.behaviour-graph :as bgraph :refer [ctor-of nested? pred-fn-form spec-of step-fns]]
            [writ.spec.returns :as returns]
            [writ.spec.routing :as routing]))

(defn defns-of
  "The lowered defns of e's target that its graph is read against: the
  target's own, with each step a `step` form maps to other fns read as a
  fn of its own (writ.spec.behaviour-graph/with-step-maps)."
  [e]
  (bgraph/with-step-maps e (returns/target-defns (:target e))))

(defn entry-type
  "The type of the input the graph starts from: :in, or the first step's
  ann, or its nested spec's :in."
  [e]
  (let [entry (ffirst (:behaviour-graph e))]
    (cond (contains? e :in) (:in e)
          (nested? entry) (:in (second (spec-of entry)))
          :else (first (:params (get (:anns e) entry))))))

(defn tag-test
  "The test that form r is tagged with one of outcomes."
  [outcomes r]
  (list 'and (list 'vector? r)
        (list 'contains? (set (mapcat (juxt identity ctor-of) outcomes)) (list 'first r))))

(defn as-law-form
  "Closed form f of the target's code as a law may say it, or nil when it
  cannot: one that holds a value the code does not show (a loop's own
  binding).  A private var of the target is named as the code names it,
  and evaluated through its var (laws/eval-in).  A map pattern's conversion of a seq, which
  calls apply, is a throw: a law's values are maps there, never seqs."
  [f]
  (let [conv? (fn [x] (and (seq? x) (= 'if (first x)) (= 4 (count x))
                           (= (list 'clojure.core/seq? (nth x 3)) (second x))
                           (some #(= % (list 'clojure.core/apply 'clojure.core/hash-map (nth x 3)))
                                 (tree-seq coll? seq (nth x 2)))))
        g (walk/prewalk (fn [x] (if (conv? x)
                                  (list 'if (second x) '(throw (ex-info "a seq read as a map" {})) (nth x 3))
                                  x))
                        f)]
    (when-not (some #(= returns/opaque %) (tree-seq coll? seq g))
      g)))

(defn- own-gives
  "The test that step call c's own code, not a step it calls, gives
  outcome o, by the conds of its return paths tagged o; nil when none
  writ reads, or the step takes other than one argument."
  [{:keys [e]} c o]
  (let [defns (defns-of e)
        called (returns/step-of c)
        [param :as ps] (returns/params-of defns called)
        own (filter #(and (= o (:tag %)) (not (:call %)))
                    (returns/step-returns (:target e) called defns {:steps (step-fns e)}))
        cs (map #(as-law-form (cons 'and (:conds %))) own)]
    (when (and (= 1 (count ps)) (seq own) (every? some? cs))
      (list 'let [param (second c)] (if (next cs) (cons 'or cs) (first cs))))))

(defn- gives-from
  "The test that step call c's result in outcome o came from step, where
  two steps the call can give it back from share o (the routing's
  :exits): from the called step's own code, or from a step it calls when
  not; nil when they do not share it, or when it cannot be told."
  [{:keys [routing] :as ctx} c step o]
  (let [called (returns/step-of c)
        froms (set (keep (fn [[s o']] (when (= o o') s)) (get-in routing [:exits called])))]
    (when (and (next froms) (= 2 (count froms)) (contains? froms called))
      (when-let [t (own-gives ctx c o)]
        (if (= step called) t (list 'not t))))))

(defn route-laws
  "The laws the routing leaves to them (writ.spec.routing): for every
  input of the driver that takes the path, the step's result there is
  not in the outcome whose edge the path does not take.  Where the call
  can give that outcome back from two steps, the called one and one it
  calls, the law is of the step's own: the result came from it
  (gives-from)."
  [{:keys [e gname preds routing] :as ctx}]
  (let [d (:fn routing)
        [param :as ps] (when d (returns/params-of (defns-of e) d))
        by-step (group-by :from (:laws routing))]
    (when (= 1 (count ps))
      (for [[step ls] (sort-by (comp str key) by-step)
            [k {:keys [outcome to path call]}] (map-indexed vector ls)
            :let [is-o (if-let [p (get-in preds [step outcome])] (pred-fn-form p call) (tag-test [outcome] call))
                  from (gives-from ctx call step outcome)
                  is-o (if from (list 'and is-o from) is-o)
                  f (as-law-form (list 'if (cons 'and (:conds path)) (list 'not is-o) true))]
            :when f]
        {:name (symbol (str gname ":" step "#route" (when (next ls) (str "." (inc k)))))
         :oid (str "behaviour." gname "." step ".route" (when (next ls) (str "." (inc k))))
         :prop (list 'forall ['in (entry-type e)]
                     (list 'let [param 'in] f))
         :explain (str "`" d "` sends " step "'s result to " (if (symbol? to) (str "`" to "`") to)
                       " on this path, so it must not be in " outcome
                       ", whose edge goes elsewhere: " (routing/show path))}))))

(defn- passes-law
  "The law of passes entry l, the kth of n on edge (step, o): on every
  input of driver d (of parameter param) taking l's path where the step
  gives o, what it passes is what l's fn makes of the value (the value
  as it is, where l has none)."
  [{:keys [e gname preds] :as ctx} d param [step o] n k {:keys [to path call arg value f]}]
  (let [is-o (if-let [p (get-in preds [step o])] (pred-fn-form p call) (tag-test [o] call))
        from (gives-from ctx call step o)
        is-o (if from (list 'and is-o from) is-o)
        law (as-law-form (list 'if (cons 'and (concat (:conds path) [is-o]))
                               (list '= arg (if f (pred-fn-form f value) value))
                               true))
        suffix (when (> n 1) (str "." (inc k)))]
    (when-not law
      ;; routing refuses a path a law cannot state (passed-on)
      (throw (ex-info (str "writ cannot state what `" d "` passes on along " step "'s " o " as a law: "
                           (routing/show path))
                      {:writ/passes [step o]})))
    {:name (symbol (str gname ":" step ":" (name o) "#passes" suffix))
     :oid (str "behaviour." gname "." step "." (name o) ".passes" suffix)
     :prop (list 'forall ['in (entry-type e)] (list 'let [param 'in] law))
     :explain (str "`passes " step "` says its " o " passes on "
                   (if f (str (pr-str (nth f 2)) ", " (first (second f)) " its value") "its value as it is")
                   ", but `" d "` passes " (if (symbol? to) (str "`" to "` ") (str to ", "))
                   "something else: " (routing/show path))}))

(defn passes-laws
  "The laws of the edges a `passes` gives a fn, where a driver routes
  them (writ.spec.routing's :passes): for every input of the driver that
  takes the path and gets the outcome there, what it passes on is what
  the fn makes of the step's value (passes-law).  One per edge and path,
  `g:step:o#passes`, `.k` where an edge has several."
  [{:keys [e routing] :as ctx}]
  (let [d (:fn routing)
        [param :as ps] (when d (returns/params-of (defns-of e) d))
        by-edge (group-by (juxt :from :outcome) (:passes routing))]
    (when (= 1 (count ps))
      (for [[edge ls] (sort-by (comp str key) by-edge)
            :let [ls (vals (into (sorted-map) (map (fn [l] [(pr-str [(:conds (:path l)) (:arg l)]) l]) ls)))]
            [k l] (map-indexed vector ls)]
        (passes-law ctx d param edge (count ls) k l)))))
