(ns writ.spec.action
  "Action properties, TLA+'s [][A]_v, as a `temporal` states them: A relates a step's
  state before to its state after, and a step that leaves the view v unchanged meets
  [A]_v whatever A says (a stutter).  quint writes it always(A.orKeep(v)), Hillel
  Wayne's \"Action Properties\" and quint's testFixture/apalache/actionProperties.qnt
  (Apache-2.0, Copyright 2022 Informal Systems) give the examples.

    (always-action A)              [][A]_state: a stutter leaves the state, the
                                   position and the value, as it was
    (always-action A :keep v)      [][A]_v
    (=> (eventually (always-action A :keep v)) (eventually p))
                                   ◇□[A]_v → ◇p
    (=> (eventually (always-action A :keep v)) (infinitely-often p))
                                   ◇□[A]_v → □◇p, also (always (eventually p))

  A is (fn [s s'] ..), s the value at the step's start and s' the value after it (for
  an outcome in :out the run ended in, the value it ended with), or the name of a fn of
  two.  The view v is a vector of keys, [:color], the value's entries under them, as
  quint's orKeep((x, y)) names variables; or (fn [s] ..) of the value, any expression
  of the state.  Without :keep the view is the whole state.

  In a spec with vars the state carries them too: A may read them, (fn [s s' v v'] ..),
  v the vars before the step and v' after it, each a map by name, as an `ensures` of
  four reads them; the view may, (fn [s v] ..); and the whole state, the view without
  :keep, is the position, the value and the vars.  A node of a state graph is then
  [step value vars] or [::end outcome value vars].

  Pure: the forms, and what [A]_v says of one step of a state graph
  (writ.spec.liveness/state-graph); writ.spec.liveness searches, writ.spec.action-proof
  proves."
  (:require [writ.prove.term :as pterm]
            [writ.spec.lasso :as ls]))

(def kinds
  "The kinds of formula an action property parses to."
  #{:always-action :action-eventually :action-infinitely-often})

(defn kind? [k] (contains? kinds k))

(defn- fn-form? [x] (and (seq? x) (contains? '#{fn fn*} (first x))))

(defn- bad! [form why]
  (throw (ex-info (str "`" (pr-str form) "`: " why) {::bad form})))

(defn- check-act! [form a]
  (cond
    (simple-symbol? a) a
    (and (fn-form? a) (vector? (second a)) (contains? #{2 4} (count (second a))) (every? simple-symbol? (second a)) (= 3 (count a))) a
    :else (bad! form (str (pr-str a) " is no action: (fn [s s'] ..) of one expression, s the value before a step and s' after it,"
                          " (fn [s s' v v'] ..) with the vars before and after it, or a fn's name"))))

(defn- check-keep! [form v]
  (cond
    (and (vector? v) (seq v) (every? keyword? v)) v
    (and (fn-form? v) (vector? (second v)) (contains? #{1 2} (count (second v))) (every? simple-symbol? (second v)) (= 3 (count v))) v
    :else (bad! form (str ":keep " (pr-str v) " is no view: a vector of the value's keys, [:x :y], or (fn [s] ..) of one expression,"
                          " (fn [s v] ..) with the vars"))))

(defn reads-vars?
  "Does action property f (parsed) read the vars: A of four, or a view of two?"
  [{:keys [act keep]}]
  (let [n #(when (fn-form? %) (count (second %)))]
    (boolean (or (= 4 (n act)) (= 2 (n keep))))))

(defn always-action?
  "Is x an (always-action A ..) form?"
  [x]
  (and (seq? x) (= 'always-action (first x))))

(defn parse-always-action
  "(always-action A & opts) as {:act A :keep v}, :keep absent for the whole state."
  [form]
  (let [[_ a & opts] form]
    (when (nil? a) (bad! form "takes an action, (fn [s s'] ..)"))
    (when (odd? (count opts)) (bad! form "takes its action, then :keep v"))
    (let [o (apply hash-map opts)]
      (when-let [extra (seq (remove #{:keep} (keys o)))]
        (bad! form (str "has unknown options " (pr-str extra) "; it takes :keep")))
      (cond-> {:act (check-act! form a)}
        (contains? o :keep) (assoc :keep (check-keep! form (:keep o)))))))

(defn- form? [x h n] (and (seq? x) (= h (first x)) (= n (count x))))

(defn parse
  "Formula f as an action property, {:kind :act :keep :q}, q parsed by parse-pred; nil
  when f is none."
  [f parse-pred]
  (cond
    (always-action? f) (assoc (parse-always-action f) :kind :always-action)
    (and (form? f '=> 3) (form? (second f) 'eventually 2) (always-action? (second (second f))))
    (let [a (parse-always-action (second (second f)))
          c (nth f 2)]
      (cond
        (form? c 'eventually 2) (assoc a :kind :action-eventually :q (parse-pred f (second c)))
        (form? c 'infinitely-often 2) (assoc a :kind :action-infinitely-often :q (parse-pred f (second c)))
        (and (form? c 'always 2) (form? (second c) 'eventually 2))
        (assoc a :kind :action-infinitely-often :q (parse-pred f (second (second c))))
        :else (bad! f "concludes neither (eventually p) nor (infinitely-often p) from ◇□[A]_v")))
    (and (seq? f) (some always-action? (tree-seq seqable? seq f)))
    (bad! f (str "nests always-action where writ reads none: (always-action A :keep v) alone, or "
                 "(=> (eventually (always-action ..)) (eventually p)) or (.. (infinitely-often p))"))))

;; --- one step ---------------------------------------------------------------------------------

(defn- end? [n] (keyword? (first n)))

(defn value-of
  "The value of state graph node n: [step value], [::end outcome value], or with the
  vars [step value vars], [::end outcome value vars]."
  [n]
  (if (end? n) (nth n 2) (second n)))

(defn vars-of
  "The vars of state graph node n, a map by name, or nil for a spec without vars."
  [n]
  (nth n (if (end? n) 3 2) nil))

(defn node
  "The state graph node of a state at step (an outcome in :out where a run ended) with
  value and, in a spec with vars, vars (nil without)."
  [step value vars]
  (cond-> (if (keyword? step) [::end step value] [step value])
    (some? vars) (conj vars)))

(defn- arity [f] (when (fn-form? f) (count (second f))))

(defn view-fn
  "The view of a state node, as a fn, for :keep v (pred-fn makes a fn of a form)."
  [keep pred-fn]
  (cond (nil? keep) identity
        (vector? keep) (fn [n] (let [v (value-of n)] (mapv #(get v %) keep)))
        (= 2 (arity keep)) (let [f (pred-fn keep)] (fn [n] (f (value-of n) (vars-of n))))
        :else (let [f (pred-fn keep)] (fn [n] (f (value-of n))))))

(defn step-ok-fn
  "Does the step from node u to node w meet [A]_v?  A fn of u and w; A or the view
  throwing is a step that does not.  pred-fn makes a fn of a form."
  [{:keys [act keep]} pred-fn]
  (let [f (pred-fn act)
        a (if (= 4 (arity act))
            (fn [u w] (f (value-of u) (value-of w) (vars-of u) (vars-of w)))
            (fn [u w] (f (value-of u) (value-of w))))
        view (view-fn keep pred-fn)]
    (fn [u w]
      ;; the view kept is a stutter: the same view, a NaN the same as itself (writ-c7d.120)
      (boolean (try (or (pterm/same (view u) (view w)) (a u w))
                    (catch Throwable _ false))))))

(defn bad-step
  "The first step of state graph g, its states in breadth-first order and each one's
  moves in order, that breaks [A]_v (ok? of the step's two nodes): [node edge], or nil."
  [g ok?]
  (first (for [u (:order g)
               ed (get-in g [:succ u])
               :when (not (ok? u (:to ed)))]
           [u ed])))

(defn restrict
  "Graph g with only the moves that meet [A]_v (ok?), each state's moves before
  restricting kept as :enabled-succ: a fairness is enabled by any move, taken only by
  one the loop may take."
  [g ok?]
  (assoc g
         :enabled-succ (:succ g)
         :succ (into {} (for [[u eds] (:succ g)] [u (filterv #(ok? u (:to %)) eds)]))))

;; --- the search's verdict -----------------------------------------------------------------

(defn- reached
  "The nodes of g reached from its first state through nodes keep holds of, in
  breadth-first order."
  [g keep]
  (if-not (keep (:init g))
    []
    (loop [q (conj clojure.lang.PersistentQueue/EMPTY (:init g)) seen #{(:init g)} out []]
      (if-let [n (peek q)]
        (let [ws (distinct (remove seen (filter keep (map :to (get-in g [:succ n])))))]
          (recur (into (pop q) ws) (into seen ws) (conj out n)))
        out))))

(defn violation
  "The verdict of the search on action property f (parsed) over state graph g under
  fairness fs: {:verdict :holds} or {:verdict :violated :positions [..]}, with :loop for
  a lasso and :step [before after] for the step that breaks [][A]_v.  ok? says whether
  a step meets [A]_v (step-ok-fn), hq whether a node meets f's q.

    (always-action A)   the first step, breadth first, that breaks [A]_v: the run to
                        it, two states the property relates at its end
    ◇□[A]_v → ◇p        a fair lasso of ¬p states whose loop's steps each meet [A]_v
    ◇□[A]_v → □◇p       a fair lasso whose loop's states are ¬p and steps meet [A]_v

  A loop's fairness is enabled by any step, taken only by one of the loop's
  (restrict)."
  [g f fs ok? hq]
  (if (= :always-action (:kind f))
    (if-let [[u ed] (bad-step g ok?)]
      {:verdict :violated :step [u (:to ed)]
       :positions (into (:start-ps g) (ls/positions-of (conj (ls/path g (:init g) #(= u %) (constantly true)) ed)))}
      {:verdict :holds})
    (let [keep #(and (contains? (:succ g) %) (not (hq %)))
          g' (restrict g ok?)
          ever? (= :action-eventually (:kind f))
          roots (if ever? (reached g keep) (filterv keep (:order g)))
          succs (fn [x] (map :to (get-in g' [:succ x])))
          found (some (fn [[_ c]] (ls/fair-part g' fs c nil)) (ls/sccs roots succs keep))]
      (if found
        (let [in-part (set (:nodes found))
              stem (ls/path g (:init g) in-part (if ever? keep (constantly true)))
              c0 (if (seq stem) (:to (peek stem)) (:init g))]
          (assoc (ls/lasso g stem (ls/loop-edges g' found c0)) :verdict :violated))
        {:verdict :holds}))))
