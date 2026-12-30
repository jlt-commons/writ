(ns writ.spec.routing
  "Where a behaviour spec's graph is routed in the code, the transitions
  the code makes, and whether they are the graph's edges.

  The code routes however it likes.  writ finds the routing in one of
  three places:

    a driver   a fn of the target that calls the steps: the one the spec
               names, {:entry f}, else one named run, handle or for the
               graph (the target's last name), that calls a step; and
               the steps' own calls of each other, as below, where some
               steps call others and the driver routes the rest
    the steps  no driver, and the steps call each other: a step's call
               of another is a transition
    nowhere    neither: the code does not route the graph (the caller,
               or writ.run, does), and there is nothing to check

  Each transition is the fn's that makes it (:by).  Where a step calls
  another, what a call of it gives back is whatever the steps it hands
  on to give back (its :exits): the driver that calls reserve, which
  calls pay, gets pay's outcomes back, and its tests of them are
  transitions from pay.  Two fns that send one outcome to different
  places are a static error naming a path of each.

  The routing code is read by writ.spec.returns, the same reading the
  steps' outcomes are read by: its return paths, each with the closed
  forms of its tests and its value, and the outcomes each step call on
  the path can still have, given the tests of its tag (or of its
  predicates, for a step read by `outcomes`).  A loop is followed round
  with its bindings' values, so a loop whose binding says the next step
  is read as the calls it makes.

  From the paths, the transitions: per step call, the step whose outcome
  value it is passed, and with which outcomes; per return, the step
  whose outcome value it returns, tagged with which outcome of the spec.
  Then:

    every transition the code makes is an edge, and every edge is one
      the code makes, else a static error naming the code path
    the value passed along is the step's outcome value (the result
      itself, for a step read by predicates), else a static error
    where the code tests a step's result in a way that does not decide
      its outcome, the route it takes is left to a law: for every result
      in outcome o that meets the path's tests, ... the law says no such
      result exists, when the path's target is not o's edge's"
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.spec.returns :as returns]))

;; --- the graph, as routing reads it ------------------------------------------------

(defn- edge
  "Where the graph sends step's outcome o."
  [{:keys [graph]} step o]
  (get-in graph [step o]))

(defn- leads-to?
  "Does edge target t lead to step `to`: is it `to`, or a fork that
  starts it?"
  [t to]
  (or (= t to) (and (seq? t) (contains? '#{all any} (first t)) (some #{to} (rest t)))))

(defn- has-fn? [g nm]
  (some? (returns/params-of (:defns g) nm)))

(defn- own-paths
  "The return paths of step s's own code, its step calls ends."
  [g s]
  (returns/step-returns (:target g) s (:defns g)
                        {:steps (:steps g) :outcomes (:outcomes g) :preds (:preds g)
                         :ctor-of (:ctor-of g) :unroll true}))

(declare forked-join)

(defn- step-exits
  "What a call of each step can give back, where the steps call each
  other: {step #{[s o]}}, each the outcome o of step s it can be.  A
  step's own outcomes, but one whose edge goes to a step its code calls
  and that no path of it returns tagged (the call gives it, not the
  step); the outcome of a join whose steps it starts that it returns,
  tagged, with what the join passes on ([join o]); and, for a step call
  it returns, whatever that step can give back."
  [g]
  (let [ctor-of (:ctor-of g)
        own (fn [s]
              (let [os (get (:outcomes g) s)]
                (if-not (and (contains? (:steps g) s) (has-fn? g s))
                  {:own os :tails #{}}
                  (let [ps (own-paths g s)
                        ctx (assoc (select-keys g [:steps]) :target (:target g))
                        called (set (for [p ps
                                          c (concat (mapcat #(returns/step-calls ctx %) (:conds p))
                                                    (returns/step-calls ctx (:closed p)))]
                                      (returns/step-of c)))
                        tagged (set (for [p ps :when (:tag p), o os
                                          :when (or (= o (:tag p)) (= (:tag p) (ctor-of o)))]
                                      o))]
                    {:own (set (remove #(and (some called (let [t (get-in g [:graph s %])]
                                                            (if (seq? t) (rest t) [t])))
                                             (not (contains? tagged %)))
                                       os))
                     :joined (set (for [p ps
                                        :let [v (:closed p)]
                                        :when (and (:tag p) (vector? v) (= 2 (count v)))
                                        :let [js (forked-join g s (second v))]
                                        :when js]
                                    [(:join js) (:tag p)]))
                     :tails (set (keep :call ps))}))))
        reads (into {} (for [s (keys (:outcomes g))] [s (own s)]))
        exits (fn exits [s seen]
                (let [{:keys [own tails joined]} (get reads s)]
                  (into (into (set (map (fn [o] [s o]) own)) joined)
                        (mapcat #(when-not (contains? seen %) (exits % (conj seen %))) tails))))]
    (into {} (for [s (keys reads)] [s (exits s #{s})]))))

(defn- with-exits
  "Graph info g with :exits, and :outcomes, per step, the outcomes a
  call of it can give back (step-exits); and :exit-preds, per step, the
  predicates of the outcomes a call of it gives back from a step read by
  predicates, so a test of one on the call decides it."
  [g]
  (let [ex (step-exits g)]
    (assoc g :exits ex
           :outcomes (into {} (for [[s os] ex] [s (set (map second os))]))
           :exit-preds (into {} (for [[s os] ex
                                      :let [ps (into {} (for [[t o] os
                                                              :let [p (get-in g [:preds t o])]
                                                              :when p]
                                                          [o p]))]
                                      :when (seq ps)]
                                  [s ps])))))

(defn- pred-exit?
  "Is [s o], an exit of a step call, an outcome of a step read by
  predicates, whose value is the result itself, not item 1 of it?"
  [g [s _]]
  (contains? (:preds g) s))

(defn- reader-opts
  "The reader's options for routing code of graph info g."
  [g unroll?]
  {:steps (:steps g) :outcomes (:outcomes g) :preds (or (:exit-preds g) (:preds g))
   :ctor-of (:ctor-of g) :unroll unroll?})

(defn- fn-paths [g nm unroll?]
  (returns/step-returns (:target g) nm (:defns g) (reader-opts g unroll?)))

(defn- calls-of
  "The step calls on path p: in its tests and in its value."
  [g p]
  (let [ctx (reader-opts g false)
        ctx (assoc ctx :target (:target g))]
    (distinct (concat (mapcat #(returns/step-calls ctx %) (:conds p))
                      (returns/step-calls ctx (:closed p))))))

(defn- calls-a-step?
  "Does fn nm of the target call a step on some path?"
  [g nm]
  (boolean (some #(or (:call %) (seq (calls-of g %))) (fn-paths g nm true))))

(defn- runs-the-graph?
  "Does fn nm of the target hand the target's graph to writ.run: call
  writ.run/run with the target, quoted?"
  [g nm]
  (let [run-var (when (find-ns 'writ.run) (find-var 'writ.run/run))
        calls-run? (fn [{:keys [op args] f :fn}]
                     (and (= :invoke op) (= :ref (:op f)) (symbol? (:name f))
                          (= run-var (try (ns-resolve (the-ns (:target g)) (:name f)) (catch Throwable _ nil)))
                          (= {:op :lit :val (:target g)} (select-keys (first args) [:op :val]))))]
    (boolean
      (and run-var
           (some #(and (map? %) (calls-run? %))
                 (tree-seq coll? #(if (map? %) (vals %) (seq %)) (:body (get (:defns g) nm))))))))

(defn find-routing
  "Where graph info g is routed: {:kind :graph :fn f} when fn f hands
  the graph to writ.run, which follows it; {:kind :driver :fn f},
  {:kind :steps} or {:kind :none}."
  [g]
  (let [steps (:steps g)]
    (cond
      (and (:entry g) (runs-the-graph? g (:entry g))) {:kind :graph :fn (:entry g)}
      (:entry g) {:kind :driver :fn (:entry g)}
      (some #(runs-the-graph? g %) (sort (keys (:defns g))))
      {:kind :graph :fn (first (filter #(runs-the-graph? g %) (sort (keys (:defns g)))))}
      :else
      (or (first (for [nm ['run 'handle (:gname g)]
                       :when (and (not (contains? steps nm)) (has-fn? g nm) (calls-a-step? g nm))]
                   {:kind :driver :fn nm}))
          (when (some #(and (has-fn? g %) (calls-a-step? g %)) steps)
            {:kind :steps})
          {:kind :none}))))

;; --- reading a path ------------------------------------------------------------------

(defn- shown
  "Closed form f of path p as the source reads it: each destructured
  name by its name (returns/readable)."
  [p f]
  (returns/readable (:names p) f))

(defn show
  "Path p of routing fn nm as text: what it calls or returns, and when,
  with what its destructured names take apart."
  [p]
  (let [v (shown p (:closed p))
        cs (map #(shown p %) (:conds p))]
    (str (pr-str v)
         (when (seq cs) (str ", when " (str/join " and " (map pr-str cs))))
         (returns/show-where (cons v cs)))))

(defn- ctx-of [g] (assoc (reader-opts g true) :target (:target g)))

(defn- exits-of
  "The exits of step call c: what a call of its step gives back, [s o]
  each (step-exits), or its own outcomes where g has no exits."
  [g c]
  (let [s (returns/step-of c)]
    (or (seq (get (:exits g) s)) (map (fn [o] [s o]) (get-in g [:outcomes s])) [[s nil]])))

(defn- source-of
  "The step call whose outcome value closed form v is, as [call ok?
  kind]: ok? when v is that value, item 1 of a tagged result (kind
  :item) or the result itself of a step read by predicates (kind
  :whole), of the step the call gives it back from (exits-of); [call
  false] when v is built from one call's result otherwise; nil when v
  holds no step's result."
  [g v]
  (let [ctx (ctx-of g)
        [c i] (returns/item-of ctx v)]
    (cond
      (and c (= 1 i) (some #(not (pred-exit? g %)) (exits-of g c))) [c true :item]
      (and (returns/step-call? ctx v) (some #(pred-exit? g %) (exits-of g v))) [v true :whole]
      :else (when-let [c (first (returns/step-calls ctx v))] [c false]))))

(defn- residual
  "The tests on path p that mention step call c and do not decide its
  outcome: a tag test or a predicate already narrowed it."
  [g p c]
  (let [ctx (ctx-of g)]
    (vec (for [t (:conds p)
               :when (some #(= c %) (tree-seq coll? seq t))
               :when (not (returns/decides? ctx t))]
           t))))

(defn- over-result
  "Closed form f with step call c as `r`, when that leaves it a form of r
  alone (no input, no loop's value): nil otherwise."
  [f c ins]
  (let [g (walk/prewalk-replace {c 'r} f)
        syms (set (filter symbol? (tree-seq coll? seq g)))]
    (when-not (or (some ins syms) (contains? syms returns/opaque)
                  (some #(= c %) (tree-seq coll? seq g)))
      g)))

(defn- transition
  "The transition step call c on path p makes to `to`: one per outcome c
  can have there, of whichever step gives it back (step-exits), of the
  kind the value passed on is (source-of): item 1 of a tagged result, or
  the result itself of a step read by predicates."
  ([g p c to how] (transition g p c to how nil))
  ([g p c to how kind]
  (let [called (returns/step-of c)
        fits? (fn [x] (case kind :item (not (pred-exit? g x)) :whole (pred-exit? g x) true))]
    (for [o (sort-by str (returns/narrowed (assoc (ctx-of g) :narrow (:narrow p)) c))
          :let [exits (filter #(= o (second %)) (get (:exits g) called))]
          :when (or (empty? exits) (some fits? exits))
          from (or (seq (sort-by str (keep (fn [[s :as x]] (when (fits? x) s)) exits)))
                   [called])]
      {:from from :outcome o :to (if (= :as-is to) o to) :call c :path p
       :how how :residual (residual g p c)}))))

(defn- show-target [t] (if (symbol? t) (str "`" t "`") (str t)))

(defn- bgraph-shown
  "Step s of graph info g as a message names it: a join by its form."
  [g s]
  (if-let [{:keys [members combine]} (get-in g [:joins s])]
    (str "`" (if combine (str "(join " (pr-str members) " ...)") (pr-str (cons 'join members))) "`")
    (str "`" s "`")))

;; --- a join: what the code does with the results of the steps it joins ----------------
;;
;; A join has no code of its own.  The code calls each step it joins, in
;; futures, core.async, pmap or one after another (writ reads the
;; scheduling away, returns/unscheduled), tests their tags, and passes on
;; what the join says: the vector of their values where it gives every
;; step's, or, by the default combination, the value of the first step
;; that is not :ok where the join gives that step's outcome.  The join's
;; outcome on a path is worked out from the outcomes each step's call can
;; still have there; a step the path does not call can have any of its
;; outcomes.

(defn- member-of
  "[join index] of step s, a step a join of g names, or nil."
  [g s]
  (first (for [[j {:keys [members]}] (:joins g)
               [i m] (map-indexed vector members)
               :when (= s m)]
           [j i])))

(defn- passes-member?
  "Is s a step a join of g names whose edges `passes` gives a fn?"
  [g s]
  (boolean (and (member-of g s) (some #(= s (first %)) (keys (:passes g))))))

(defn- join-source
  "What closed form v passes on of a join's steps' results:
  {:join j :kind :all :calls [c ..] :args [x ..]} for the vector of each
  one's value, in the join's order, {:join j :kind :item :i i :call c :arg
  x} for one's value; nil when it is neither.  Of a step whose edges
  `passes` gives a fn, x may be any form of its one call's result: what
  it is must be what the fn makes of the value (join-passes)."
  [g v]
  (let [ctx (assoc (reader-opts g true) :target (:target g))
        item (fn [f] (or (let [[c i] (returns/item-of ctx f)] (when (and c (= 1 i)) c))
                         ;; one call of such a step, any other call inside its argument
                         (let [cs (distinct (returns/step-calls (ctx-of g) f))
                               [c :as ms] (filter #(passes-member? g (returns/step-of %)) cs)]
                           (when (and (= 1 (count ms))
                                      (every? (fn [x] (some #(= x %) (tree-seq coll? seq c))) cs))
                             c))))]
    (cond
      (and (vector? v) (seq v) (every? item v))
      (let [cs (mapv item v)
            ms (map #(member-of g (returns/step-of %)) cs)
            j (first (first ms))]
        (when (and j (every? #(= j (first %)) ms)
                   (= (get-in g [:joins j :members]) (mapv returns/step-of cs)))
          {:join j :kind :all :calls cs :args (vec v) :v v}))
      (item v)
      (let [c (item v)]
        (when-let [[j i] (member-of g (returns/step-of c))]
          {:join j :kind :item :i i :call c :arg v :v v})))))

(defn- join-combos
  "Every combination of the outcomes the steps of join can have on path
  p: a step's call on p (calls, or the path's own) narrows it, a step p
  does not call can have any of its outcomes."
  [g p join calls]
  (let [ctx (assoc (ctx-of g) :narrow (:narrow p))
        on-path (concat calls (calls-of g p))
        sets (for [m (get-in g [:joins join :members])
                   :let [c (first (filter #(= m (returns/step-of %)) on-path))]]
               (sort-by str (if c (returns/narrowed ctx c) (get-in g [:outcomes m]))))]
    (reduce (fn [acc os] (for [xs acc, o os] (conj xs o))) [[]] sets)))

(defn- first-other
  "The index of the first outcome of os that is not :ok, or nil."
  [os]
  (first (keep-indexed (fn [k o] (when (not= :ok o) k)) os)))

(defn- join-mismatch
  "Why passing on shown-v, js (join-source), on path p is not what the
  join passes on for some combination of combos, or nil."
  [g p {:keys [join kind i]} combos shown-v]
  (let [{:keys [members combine]} (get-in g [:joins join])
        jo-of #((:combined g) join %)
        join-shown (if combine (str "(join " (pr-str members) " ...)") (pr-str (cons 'join members)))]
    (cond
      (and (= :all kind) (not combine))
      (when-let [o (first (remove #(= :ok %) (map jo-of combos)))]
        (str "passes on " shown-v ", every step's value, where `" join-shown "` may give " o
             ", which passes on the value of the first step it joins that is not :ok: " (show p)))
      (= :all kind) nil
      combine
      (str "passes on " shown-v ", the value of `" (nth members i) "` alone, but `" join-shown
           "` passes on the vector of its steps' values: " (show p))
      :else
      (when-let [os (first (remove #(= i (first-other %)) combos))]
        (str "passes on " shown-v ", the value of `" (nth members i) "`, where `" join-shown
             "` may give " (jo-of os) " from " (pr-str os) ", which passes on "
             (if (first-other os) "the value of the first step that is not :ok" "every step's value")
             ": " (show p))))))

(defn- join-passes
  "Where `passes` gives a fn to the edges into the join of js
  (join-source) of the steps whose values path p passes on: a law entry
  per such step and outcome its call can have there, that the form
  passed for it is what the fn makes of its value (or the value as it
  is, for an outcome with no fn), as passed-on makes for an edge
  between steps; an error where writ cannot state that as a law.
  {:passes [..] :errors [..]}."
  [g p {:keys [join kind i calls call args arg v]} combos shown-v]
  (let [members (get-in g [:joins join :members])
        items (if (= :all kind) (map vector (range) calls args) [[i call arg]])
        ctx (ctx-of g)
        later (fn [t] (some (fn [x] (and (seq? x) (= v (second x)) (returns/step-call? ctx x)))
                            (tree-seq coll? seq t)))
        conds (vec (remove later (:conds p)))]
    (reduce
      (fn [acc [k c x]]
        (let [m (nth members k)
              as-is? (let [[c' n] (returns/item-of ctx x)] (and (= c c') (= 1 n)))]
          (if-not (passes-member? g m)
            acc
            (reduce
              (fn [acc o]
                (let [f (get (:passes g) [m o])]
                  (cond
                    (and (nil? f) as-is?) acc
                    (some #(= returns/opaque %) (tree-seq coll? seq (cons x conds)))
                    (update acc :errors conj (str "passes on " shown-v ", where `passes " m "` gives " o
                                                  " a fn, but writ cannot state what it passes as a law: " (show p)))
                    :else
                    (update acc :passes conj {:from m :outcome o :to join :f f :call c :arg x
                                              :path (assoc p :conds conds) :value (list 'nth c 1)}))))
              acc (sort-by str (distinct (map #(nth % k) combos)))))))
      {:passes [] :errors []}
      items)))

(defn- join-transitions
  "The transitions of path p that passes on js (join-source) to `to`
  (:as-is, the outcome a return is tagged with): the join's outcomes
  the outcomes its steps' calls can still have give, each a transition
  from the join; or an error where what is passed on is not what the
  join passes on for some of them.  :passes, the laws of what `passes`
  says the join's steps hand it (join-passes)."
  [g p {:keys [join calls call] :as js} to how shown-v]
  (let [combos (join-combos g p join (concat calls (when call [call])))
        jos (sort-by str (distinct (map #((:combined g) join %) combos)))]
    (if-let [bad (join-mismatch g p js combos shown-v)]
      {:errors [bad]}
      (let [{:keys [passes errors]} (join-passes g p js combos shown-v)]
        {:transitions (vec (for [jo jos]
                             {:from join :outcome jo :to (if (= :as-is to) jo to) :path p :how how :residual []
                              :join true}))
         :passes passes
         :errors errors}))))

(defn- how-changed
  "How closed form a, built from step call c's result, changes c's
  outcome value: \"drops part of\" where it removes keys of it, or
  takes some of its keys into a new map as they are; else \"alters\"."
  [g c a]
  (let [ctx (ctx-of g)
        value? (fn [x] (or (= x c) (let [[c' i] (returns/item-of ctx x)] (and (= c c') (= 1 i)))))
        h (when (and (seq? a) (symbol? (first a))) (symbol (name (first a))))]
    (cond
      (and (contains? '#{dissoc select-keys} h) (value? (second a))) "drops part of"
      (and (map? a) (seq a)
           (every? (fn [[k x]] (and (seq? x) (or (and (= k (first x)) (= 2 (count x)) (value? (second x)))
                                                 (and (= 'get (symbol (name (first x)))) (= 3 (count x))
                                                      (value? (second x)) (= k (nth x 2))))))
                   a))
      "drops part of"
      :else "alters")))

(defn- input-arg?
  "Is closed form a the input of routing fn with params ps, as it was:
  its one parameter, or a map pattern's conversion of it?"
  [ps a]
  (and (= 1 (count ps))
       (let [[param] ps]
         (or (= param a)
             (and (seq? a) (= 'if (first a)) (= 4 (count a)) (= param (nth a 3))
                  (= (list 'clojure.core/seq? param) (second a)))))))

(defn- passed-on
  "What passing on closed form v, built from step call c's result, along
  the transitions ts does, where `passes` gives some of their edges a fn:
  {:transitions ts :passes [..]}, a law entry per edge with one (what is
  passed must be what its fn makes of the value), and an error where v
  is not the value as it is (ok? false) on an edge with none.  nil where
  no edge of ts has one."
  [g p {:keys [c v ts ok? shown-v bad]}]
  (when (some #(get (:passes g) [(:from %) (:outcome %)]) ts)
    (let [;; the path's tests of what is done with the value after it is passed say
          ;; nothing of what is passed
          later (fn [t] (some (fn [x] (and (seq? x) (= v (second x)) (returns/step-call? (ctx-of g) x)))
                              (tree-seq coll? seq t)))
          conds (vec (remove later (:conds p)))
          opaque? (some #(= returns/opaque %) (tree-seq coll? seq (cons v conds)))]
      (reduce (fn [acc {:keys [from outcome to]}]
                (if-let [f (get (:passes g) [from outcome])]
                  (if opaque?
                    (update acc :errors conj (str shown-v ", along " from "'s " outcome ", which `passes` gives a fn,"
                                                  " but writ cannot state what it passes as a law: " (show p)))
                    (update acc :passes conj {:from from :outcome outcome :to to :f f :call c :arg v
                                              :path (assoc p :conds conds)
                                              :value (if (pred-exit? g [from outcome]) c (list 'nth c 1))}))
                  (if ok? acc (update acc :errors conj (bad)))))
              {:transitions (vec ts) :passes [] :errors []}
              ts))))

(defn- arrive-of
  "What call c of path p of a driver d says of how the run gets to its
  step: from the start, with the driver's input as it was, or from the
  step or join whose result it is passed.  A value passed on that is
  not that, the step's outcome value or the join's, is an error: the
  driver alters it, drops part of it, or invents it."
  [g d p c]
  (let [arg (second c)
        to (returns/step-of c)
        shown-arg (pr-str (shown p arg))]
    (if (empty? (returns/step-calls (ctx-of g) arg))
      (let [ps (returns/params-of (:defns g) d)
            earlier (remove #(= c %) (calls-of g p))]
        (cond
          (and (not= to (:entry-step g)) (seq earlier))
          {:errors [(str "passes `" to "` " shown-arg ", which holds no step's result: it invents the value"
                         " the graph passes on to `" to "`: " (show p))]}
          (and (= to (:entry-step g)) (= 1 (count ps)) (not (input-arg? ps arg))
               (not (symbol? arg)))
          {:errors [(str "passes `" to "`, the first step, " shown-arg ", not its input as it was: "
                         "the graph starts `" to "` on the spec's input: " (show p))]
           :transitions [{:from :start :outcome nil :to to :call c :path p}]}
          :else {:transitions [{:from :start :outcome nil :to to :call c :path p}]}))
      (let [[s ok? kind] (source-of g arg)
            js (join-source g arg)
            bad #(str "passes `" to "` " shown-arg ", which " (how-changed g s arg)
                      " the outcome value of " (pr-str (shown p s))
                      ", where the graph passes it on as it is: " (show p))
            passed (when (and s (not js))
                     (passed-on g p {:c s :v arg :ok? ok? :shown-v (str "passes `" to "` " shown-arg) :bad bad
                                     :ts (if ok? (transition g p s to :call kind) (transition g p s to :call))}))]
        (cond
          js (join-transitions g p js to :call (str shown-arg " to `" to "`"))
          passed passed
          ok? {:transitions (transition g p s to :call kind)}
          :else {:errors [(bad)]
                 ;; the route is still the one the code takes: no missing-edge noise
                 :tampered (vec (transition g p s to :call))})))))

(defn- tagged-end
  "What the tagged return of path p of driver d says: its value is the
  outcome value of a step, or what a join passes on."
  [g d p err]
  (let [v (:closed p)
        item (when (and (vector? v) (= 2 (count v))) (second v))
        [s ok? kind] (when item (source-of g item))
        js (when item (join-source g item))
        passed (when (and s (not js))
                 (passed-on g p {:c s :v item :ok? ok? :shown-v (str "`" d "` returns " (pr-str (shown p v)))
                                 :ts (if ok? (transition g p s (:tag p) :returns kind) (transition g p s (:tag p) :returns))
                                 :bad #(str "`" d "` returns " (pr-str (shown p v)) ", whose value " (how-changed g s item)
                                            " the outcome value of " (pr-str (shown p s)) ", where the graph passes it on as it is: "
                                            (show p))}))]
    (cond
      js (update (join-transitions g p js (:tag p) :returns (pr-str (shown p item)))
                 :errors #(vec (for [m %] (str "`" d "` " m))))
      passed passed
      ok? {:transitions (transition g p s (:tag p) :returns kind)}
      s (merge (err "returns " (pr-str (shown p v)) ", whose value " (how-changed g s item) " the outcome value of "
                    (pr-str (shown p s)) ", where the graph passes it on as it is: " (show p))
               {:tampered (vec (transition g p s (:tag p) :returns))})
      (empty? (calls-of g p)) (err "returns " (pr-str (shown p v)) " without running a step: " (show p))
      :else (err "returns " (pr-str (shown p v)) ", whose value is no step's outcome value: " (show p)))))

(defn- driver-path
  "What path p of driver d does: {:transitions [...] :errors [...]
  :open [...]}."
  [g d p]
  (let [v (:closed p)
        err (fn [& msg] {:errors [(apply str "`" d "` " msg)]})
        arrive (for [c (calls-of g p)]
                 (update (arrive-of g d p c) :errors
                         #(vec (for [m %] (if (str/starts-with? m "`") m (str "`" d "` " m))))))
        end (cond
              ;; the call is too large to spell, so open below
              (and (:call p) (not (seq? v))) nil
              (:call p) {:transitions (transition g p v :as-is :returns)}
              (:tag p) (tagged-end g d p err)
              (:plain p) (err "returns " (pr-str (shown p v)) ", which is tagged with no outcome in :out: " (show p))
              :else nil)
        open (when-let [why (or (:unread p) (when-not (or (:call p) (:tag p) (:plain p)) (:open p)))]
               {:open [{:path p :why why}]})]
    (update (apply merge-with into {:transitions [] :errors [] :open [] :tampered [] :passes []} end open arrive)
            :transitions (fn [ts] (mapv #(assoc % :by d) ts)))))

(defn- forked-join
  "join-source of closed form v, when it is what a join passes on whose
  steps step starts (its fork, :join-forks); else nil."
  [g step v]
  (when-let [js (join-source g v)]
    (when (= step (get-in g [:join-forks (:join js)])) js)))

(defn- forked-results
  "The join whose steps step starts, when closed form v holds the result
  of a call of one of them; else nil."
  [g step v]
  (first (for [[j f] (:join-forks g)
               :when (= step f)
               :let [ms (set (get-in g [:joins j :members]))]
               :when (some #(ms (returns/step-of %)) (returns/step-calls (ctx-of g) v))]
           j)))

(defn- own-join-passes
  "Errors for `passes` on the edges into a join whose steps `step`
  starts in its own code: as for an edge a step routes, what it hands on
  is what its code does, and `passes` is for a value a driver hands on."
  [step passes]
  (for [m (distinct (map :from passes))]
    (str "`passes " m "` says what `" m "` hands the join, but `" step "` starts the join's steps and"
         " hands their values on in its own code, so what it passes on is what its code hands on;"
         " `passes` is for a value a driver hands on")))

(defn- step-join-call
  "What step's call c of `to`, on path p, passing on what join js passes
  on, does: a transition from the join for each outcome the join can
  give there, each of which the graph must send to `to`."
  [g step p c js]
  (let [to (returns/step-of c)
        {:keys [transitions errors passes]} (join-transitions g p js to :call (str (pr-str (shown p (second c))) " to `" to "`"))
        bad (remove #(leads-to? (edge g (:from %) (:outcome %)) to) transitions)]
    {:transitions (mapv #(assoc % :call c :by step) transitions)
     :errors (vec (concat (for [m errors] (str "step `" step "` " m))
                          (own-join-passes step passes)
                          (for [{:keys [from outcome]} (take 1 bad)]
                            (str "step `" step "` sends " (bgraph-shown g from) "'s " outcome " to `" to
                                 "`, but the graph sends it to " (show-target (edge g from outcome)) ": " (show p)))))}))

(defn- step-join-end
  "What step's tagged return on path p, of what join js passes on, does:
  it gives the join's outcome, its tag, which the join must give there,
  ending the run where the graph sends it."
  [g step p js]
  (let [{:keys [transitions errors passes]} (join-transitions g p js :as-is :returns (pr-str (shown p (second (:closed p)))))
        tag (:tag p)
        other (first (remove #(= tag (:outcome %)) transitions))]
    {:transitions (vec (for [t transitions
                             :when (and (= tag (:outcome t)) (keyword? (edge g (:from t) tag)))]
                         (assoc t :to (edge g (:from t) tag) :by step)))
     :errors (vec (concat (for [m errors] (str "step `" step "` " m))
                          (own-join-passes step passes)
                          (when other
                            [(str "step `" step "` returns " (pr-str (shown p (:closed p))) ", tagged " tag
                                  ", where " (bgraph-shown g (:from other)) " gives " (:outcome other) ": " (show p))])
                          (when-not (contains? (get-in g [:graph (:join js)]) tag)
                            [(str "step `" step "` returns " (pr-str (shown p (:closed p))) ", what "
                                  (bgraph-shown g (:join js)) " passes on, tagged " tag ", which is no outcome of it: "
                                  (show p))])))}))

(defn- step-path
  "What path p of step `step`'s own code does, when the steps route:
  each step it calls is a transition, by the outcomes whose edges go
  there; a tagged return is the step's outcome.  Where step starts the
  steps a join waits for, a call it passes what the join passes on to
  is a transition from the join, and a tagged return of it is the
  join's outcome.  A path that may call a step it does not show is open."
  [g step p]
  (let [calls (calls-of g p)
        by (fn [t] (filter #(leads-to? (edge g step %) t) (keys (get-in g [:graph step]))))
        end-js (when (and (:tag p) (vector? (:closed p)) (= 2 (count (:closed p))))
                 (forked-join g step (second (:closed p))))]
    (apply merge-with into {:transitions [] :errors [] :open []}
           (concat
             (for [c calls :let [t (returns/step-of c) js (forked-join g step (second c))]]
               (cond
                 js (step-join-call g step p c js)
                 (seq (by t))
                 {:transitions (vec (for [o (sort-by str (by t))]
                                      {:from step :outcome o :to t :call c :path p :how :call :residual []
                                       :by step}))}
                 (forked-results g step (second c))
                 (let [j (forked-results g step (second c))]
                   {:errors [(str "step `" step "` passes `" t "` " (pr-str (shown p (second c)))
                                  ", which is not what " (bgraph-shown g j) " passes on, the vector of its steps' values"
                                  " in its order, or the value of the one whose outcome it gives: " (show p))]})
                 :else
                 {:errors [(str "step `" step "` calls `" t "`, but the graph has no edge from `" step "` to `"
                                t "`: " (show p))]}))
             (when (:unread p) [{:open [{:path p :why (:unread p) :by step}]}])
             (when end-js [(step-join-end g step p end-js)])
             (when-let [o (and (:tag p) (not end-js)
                               (some #(when (or (= % (:tag p)) (= (:tag p) ((:ctor-of g) %))) %)
                                     (keys (get-in g [:graph step]))))]
               (when (keyword? (edge g step o))
                 [{:transitions [{:from step :outcome o :to (edge g step o) :path p :how :returns :residual []
                                  :by step}]}]))))))

;; --- checking the transitions against the graph ----------------------------------------

(defn- inputs
  "The symbols that stand for routing fn nm's inputs in closed forms."
  [g nm]
  (set (returns/params-of (:defns g) nm)))

(defn- verdicts
  "Of transitions ts of routing fn `who` (a name, for messages): the
  static errors, the laws, and the routes left open."
  [g who ts ins]
  (let [entry (:entry-step g)
        ;; one verdict per route; the first path that takes it shows it
        ts (vals (into {} (map (fn [t] [((juxt :from :outcome :to) t) t])) (reverse ts)))]
    (reduce
      (fn [acc {:keys [from outcome to path residual call]}]
        (cond
          (= :start from)
          (if (= to entry) acc
              (update acc :errors conj (str who " calls `" to "` first, but the graph starts at `" entry "`: "
                                            (show path))))
          (leads-to? (edge g from outcome) to) acc
          (seq residual)
          (if-let [rs (seq (keep #(over-result % call ins) residual))]
            (if (= (count rs) (count residual))
              (update acc :laws conj {:from from :outcome outcome :to to :when (vec rs) :call call :path path :fn who})
              (update acc :open conj {:path path :why (str "its tests of " from "'s result mention more than it")}))
            (update acc :open conj {:path path :why (str "its tests of " from "'s result mention more than it")}))
          :else
          (update acc :errors conj
                  (str who " sends " from "'s " outcome " to " (if (symbol? to) (str "`" to "`") to)
                       ", but the graph sends it to "
                       (let [e (edge g from outcome)] (if (symbol? e) (str "`" e "`") e))
                       ": " (show path)))))
      {:errors [] :laws [] :open []}
      ts)))

(defn- missing
  "An edge of the graph no transition of ts takes: who routes none of
  them."
  [g ts who-of]
  (let [taken (set (map (juxt :from :outcome :to) ts))
        member? (set (mapcat :members (vals (:joins g))))]
    (for [[step edges] (:graph g)
          :when (or (and (contains? (:steps g) step) (not (member? step)))
                    (contains? (:joins g) step))
          [o t] (sort-by (comp str key) edges)
          :when (if (and (seq? t) (contains? '#{all any} (first t)))
                  (not-every? #(contains? taken [step o %]) (rest t))
                  (not (contains? taken [step o t])))
          :let [msg (who-of step o t)]
          :when msg]
      msg)))


(defn- step-calls
  "The transitions the steps' own code makes by calling a step, where a
  driver routes the rest: {:transitions [...] :errors [...] :open [..]}."
  [g]
  (let [read (apply merge-with into {:transitions [] :errors [] :open []}
                    (for [s (sort (:steps g)) :when (has-fn? g s) p (fn-paths g s true)]
                      (step-path g s p)))]
    {:transitions (filterv #(= :call (:how %)) (:transitions read))
     :errors (:errors read)
     :open (:open read)}))

(defn- clashes
  "Where two fns route a step's outcome, and send it to different places:
  one error per such outcome, naming a path of each.  A route left to a
  law (a test that does not decide the outcome) is not a clash."
  [ts]
  (for [[[from o] group] (sort-by (comp str key) (group-by (juxt :from :outcome) ts))
        :when (not= :start from)
        :let [sure (remove #(seq (:residual %)) group)
              ;; a step's own call first, then the driver's
              firsts (vals (into (sorted-map) (map (fn [t] [[(if (= (:by t) (:from t)) 0 1) (str (:to t)) (str (:by t))] t]))
                                 sure))
              [a b] (first (for [a firsts, b firsts
                                 :when (and (not= (:by a) (:by b)) (not= (:to a) (:to b)))]
                             [a b]))]
        :when a]
    (str from "'s " o " goes to " (show-target (:to a)) " in `" (:by a) "`, " (show (:path a))
         ", and to " (show-target (:to b)) " in `" (:by b) "`, " (show (:path b)))))

(defn- own-passes-errors
  "A `passes` on an edge a step routes in its own code, calling the next
  step or returning the run's end: what it passes on is its call's
  argument, or its value, never the fn's."
  [g ts]
  (for [[[st o] _] (sort-by (comp str key) (:passes g))
        :when (some #(and (= st (:from %) (:by %)) (= o (:outcome %))) ts)]
    (str "`passes " st "` gives a fn for " o ", but `" st "` routes that edge in its own code, so what it"
         " passes on is what its code hands on; `passes` is for a value a driver hands on")))

(defn- driver-routing
  "extract's routing r where driver d routes the graph."
  [g r d]
  (if-not (has-fn? g d)
    (assoc r :transitions [] :laws [] :open []
           :errors [(str "`:entry " d "`: `" (:target g) "` defines no fn `" d "`")])
    (let [g (with-exits g)
          read (apply merge-with into {:transitions [] :errors [] :open [] :tampered [] :passes []}
                      (map #(driver-path g d %) (fn-paths g d true)))
          own (step-calls g)
          ts (:transitions read)
          v (verdicts g (str "`" d "`") ts (inputs g d))
          all (into (vec (:transitions own)) ts)
          by-steps? (seq (:transitions own))]
      (assoc r :transitions all
             :passes (:passes read)
             :errors (vec (concat (:errors own) (:errors read) (clashes all) (:errors v)
                                  (own-passes-errors g (:transitions own))
                                  (missing g (into all (:tampered read))
                                           (fn [s o t] (str "the graph sends " s "'s " o " to "
                                                            (show-target t) ", but no path of `" d "`"
                                                            (when by-steps? " or of the steps' own code")
                                                            " does")))))
             :laws (:laws v)
             :open (vec (concat (:open own) (:open read) (:open v)))))))

(defn- steps-missing
  "Why the steps' own code, whose calls are called, does not take edge
  (s, o) to t; nil where nothing need."
  [g called member? s o t]
  (cond
    ;; a step a join waits for hands its result to the join
    (and (member? s) (contains? (:joins g) t)) nil
    (and (seq? t) (contains? '#{all any} (first t)))
    (when-let [m (first (remove #(contains? called [s %]) (rest t)))]
      (str "the graph sends " s "'s " o " to " (pr-str t) ", but no path of `" s
           "` calls `" m "`, and no fn of the target routes it"))
    (and (keyword? t) (contains? (:join-forks g) s))
    (str "the graph sends " (bgraph-shown g s) "'s " o " to " t ", but no path of `"
         (get-in g [:join-forks s]) "`, which starts the steps it joins, gives it")
    (and (symbol? t) (not (contains? called [s t])))
    (str "the graph sends " (bgraph-shown g s) "'s " o " to `" t "`, but "
         (if-let [f (get-in g [:join-forks s])]
           (str "`" f "`, which starts the steps it joins, does not call it with what it passes on")
           (str "`" s "` does not call it"))
         ", and no fn of the target routes it")))

(defn- steps-routing
  "extract's routing r where the steps call each other."
  [g r]
  (let [read (apply merge-with into {:transitions [] :errors [] :open []}
                    (for [s (sort (:steps g)) :when (has-fn? g s) p (fn-paths g s true)]
                      (step-path g s p)))
        ts (:transitions read)
        called (set (for [t ts :when (= :call (:how t))] [(:from t) (:to t)]))
        member? (set (mapcat :members (vals (:joins g))))]
    (assoc r :transitions ts :laws [] :open (:open read)
           :errors (vec (concat (:errors read)
                                (own-passes-errors g ts)
                                (missing g ts #(steps-missing g called member? %1 %2 %3)))))))

(defn extract
  "The routing of graph info g, a map of :target, :defns (the target's,
  lowered), :graph {step {outcome target}}, :entry-step, :steps (the fn
  steps), :outcomes {step #{o}}, :preds {step {o (fn [call] test)}},
  :ctor-of, :gname and :entry (the spec's :entry, or nil):
  {:kind :fn :exits {step #{[s o]}} :transitions [{:from :outcome :to
  :path :by}] :errors [msg]
  :laws [{:from :outcome :to :when [test of r] :path :fn}] :open [{:path
  :why :by}]}, :by the step an open path is in, when it is a step's."
  [g]
  (let [{:keys [kind] :as r} (find-routing g)
        r (assoc r :exits (step-exits g))]
    (case kind
      (:none :graph) (assoc r :transitions [] :errors [] :laws [] :open [])
      :driver (driver-routing g r (:fn r))
      :steps (steps-routing g r))))
