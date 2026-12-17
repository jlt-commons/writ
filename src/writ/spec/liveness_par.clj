(ns writ.spec.liveness-par
  "The steps an `all` starts, as a ranking's transition system has them
  (writ.spec.liveness-rank): every interleaving of the branches, which the
  search (writ.spec.model-search/moves-of) runs, stated as positions and
  transitions the kernel's system (writ.lean.temporal) takes like any other.

  A fork's position is where each branch is, together: a step of its
  branch, or the outcome its member reached the join with, and which branch
  moved last (`:at`), the state a property reads (its step, its value), as
  the search's state is that branch's.  Its value is the vector of the
  branches' values.  Its transitions:

    enter    the fork's step's outcome to the fork's first position, each
             branch at its first step on the value passed, one per branch
             taken as moving last
    branch   a branch's step's outcome to its next step, or to the join; the
             last to reach the join gives the join's outcome, combined as
             the spec says, and goes on along its edge
    event    an event from outside at a branch's step (an `on`), as one
             outside a fork is (writ.spec.behaviour-env), on as the branch's
             step's outcome goes

  A position's type is the Tuple of its branches' types; the invariants
  :invariant names hold of each branch's value, as an invariant's induction
  proves them of each branch's states; a rank is the sum of each branch's
  rank at its step (a branch at the join counts none).  In a spec with vars
  they are one state the branches share, set around a branch's step and read
  after it (writ.spec.liveness-rank/run-form): a branch's step may change
  what another sees, and every order of the steps is a path of transitions,
  so these are all the states a behaviour can be in, as the model checker's
  interleavings are (writ.spec.model-check).  An `any` is no fork here: its race is a
  choice of the step that wins, one transition each."
  (:require [clojure.string :as str]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.env-graph :as env]
            [writ.spec.interface :as iface]))

(defn par? [pos] (and (map? pos) (contains? pos :cs)))

(defn forks
  "The `all` forks of e: [{:from :o :bs [branch ..] :ms [member ..] :j join :regions [#{step}
  ..] :arrive [[o ..] ..]}], :arrive the outcomes on which each member reaches the join."
  [e]
  (let [graph (into {} (:behaviour-graph e))]
    (vec (for [j (keys (:behaviour-joins e))
               :let [{:keys [from o branches]} (bgraph/fork-of e j)]
               :when from]
           (let [bs (mapv first branches)
                 ms (mapv second branches)]
             {:from from :o o :bs bs :ms ms :j j
              :regions (mapv #(:steps (bgraph/region graph %)) bs)
              :arrive (mapv (fn [m] (vec (sort-by str (for [[o' t] (get graph m) :when (= j t)] o')))) ms)})))))

(defn branch-steps
  "Every step on a branch of one of e's `all` forks."
  [e]
  (into #{} (mapcat #(apply concat (:regions %))) (forks e)))

(defn- id-of
  "A name for the fork position, as a law's name may carry it: the fork's step and outcome,
  each branch's step (or member=outcome at the join), the branch that moved last."
  [{:keys [from o]} cs at]
  (str from ":" (name o) "_"
       (str/join "+" (map #(if (vector? %) (str (first %) "=" (name (second %))) (str %)) cs))
       "_" at))

(defn position
  "Fork f's position where its branches are at cs (a step, or [member outcome] at the
  join, each), branch at having moved last."
  [f cs at]
  {:fork [(:from f) (:o f)] :cs cs :at at :id (id-of f cs at)})

(defn positions-of
  "The positions of fork f: each branch at a step of its region or at the join with one
  of its member's outcomes, not all at the join, each branch that may have moved last."
  [f]
  (let [choices (mapv (fn [region m os] (vec (concat (sort-by str region) (map #(vector m %) os))))
                      (:regions f) (:ms f) (:arrive f))
        combos (reduce (fn [acc xs] (for [c acc, x xs] (conj c x))) [[]] choices)]
    (vec (for [cs combos
               :when (some symbol? cs)
               at (range (count cs))]
           (position f cs at)))))

(defn focus-step
  "The step a property reads at fork position pos: the step of the branch that moved last,
  or the join when it reached it."
  [f pos]
  (let [c (nth (:cs pos) (:at pos))]
    (if (symbol? c) c (:j f))))

(defn fork-of-pos [fs pos] (first (filter #(= (:fork pos) [(:from %) (:o %)]) fs)))

(defn- joined-value
  "The form of what join j passes on once its members gave outcomes os, values vform (the
  vector of the branches' values, in the fork's order): the vector of the members' values,
  in the join's order, for a combination or an all-:ok one, else the first member's whose
  outcome is not :ok."
  [e f os jo vform]
  (let [members (get-in e [:behaviour-joins (:j f) :members])
        k-of (into {} (map-indexed (fn [k m] [m k]) (:ms f)))
        by-member (mapv #(get k-of %) members)
        os-m (mapv #(nth os %) by-member)]
    (if (or (get-in e [:behaviour-joins (:j f) :combine]) (= :ok jo))
      (vec (for [k by-member] (list 'clojure.core/nth vform k)))
      (list 'clojure.core/nth vform (nth by-member (first (keep-indexed (fn [i x] (when (not= :ok x) i)) os-m)))))))

(defn- enter-transitions
  "The transitions into fork f: its step's outcome to its first position, each branch
  taken as the one that moved last."
  [f]
  (for [at (range (count (:bs f)))
        :let [to (position f (:bs f) at)]]
    {:kind :par-enter :fork f :from (:from f) :o (:o f) :to to
     :id (str (:from f) ":" (name (:o f)) "->" (:id to))}))

(defn- join-outcome
  "The outcome join j of e gives once the branches are at it, cs ([member outcome] each,
  in the fork's order), by the members' order."
  [e f cs]
  (let [by (into {} (map (juxt first identity) cs))]
    (bgraph/combined e (:j f) (mapv #(second (get by %)) (get-in e [:behaviour-joins (:j f) :members])))))

(defn- move
  "The transition of branch k of fork position pos, at step s, by its outcome o to nxt: to
  the next position, or, the last to reach the join, on along the join's edge; nil when
  the join's combination gives no outcome (the run stops there)."
  [{:keys [e graph f]} pos k s [o nxt]]
  (let [cs (assoc (:cs pos) k (if (= (:j f) nxt) [s o] nxt))
        base {:kind :par-move :fork f :from pos :k k :step s :o o :cs cs
              :id (str (:id pos) "." s ":" (name o))}]
    (if-not (every? vector? cs)
      (assoc base :to (position f cs k))
      (when-let [jo (join-outcome e f cs)]
        (let [t (get-in graph [(:j f) jo])]
          (cond-> (assoc base :to t :joined jo :os (mapv second cs))
            (bgraph/fork? t) (assoc :unstated (str "the join " (:j f) " goes on to steps at once"))))))))

(defn transitions
  "The transitions of e's `all` forks, each {:id :from :to :kind :par-enter|:par-move|:par-env
  ..}: the fork's step's outcome into it, and each branch's step's outcome (its code's, or
  an event's, :env the event's transition, writ.spec.behaviour-env/transitions) from each
  of its positions; :unstated why where a join goes on to steps at once."
  [e]
  (let [graph (into {} (:behaviour-graph e))
        env-edge? (set (map (fn [[s o]] [s o]) (env/env-edges e)))
        evs (group-by :from (benv/transitions e))]
    (vec (for [f (forks e)
               tr (concat (enter-transitions f)
                          (for [pos (positions-of f)
                                [k s] (map-indexed vector (:cs pos))
                                :when (symbol? s)
                                tr (concat
                                     (for [[o :as edge] (sort-by (comp str key) (get graph s))
                                           :when (not (env-edge? [s o]))]
                                       (move {:e e :graph graph :f f} pos k s edge))
                                     (for [ev (get evs s)
                                           :let [tr (move {:e e :graph graph :f f} pos k s [(:o ev) (:to ev)])]
                                           :when tr]
                                       (assoc tr :kind :par-env :env ev)))]
                            tr))
               :when tr]
           tr))))

(defn run-form
  "Fork transition tr from the value `in` reaches a state arrival holds of, every way
  (:all) or some way (:some).  An event's (:par-env) is its transition's form
  (writ.spec.behaviour-env/transition-form) on the branch's value, opts :state setting
  the vars around each value of its parameters, and :some a fn of the event's
  transition, the value's form and the arrival giving the form that some value takes it
  there."
  ([ctx tr arrival mode] (run-form ctx tr arrival mode nil))
  ([ctx tr arrival mode opts]
  (case (:kind tr)
    :par-env
    (let [{:keys [k fork env]} tr
          after #(list 'clojure.core/assoc 'in k %)
          arr (if (:joined tr)
                #(arrival (joined-value (:e ctx) fork (:os tr) (:joined tr) (after %)))
                #(arrival (after %)))
          x (list 'clojure.core/nth 'in k)]
      (if (= :all mode)
        (benv/transition-form env x arr (select-keys opts [:state]))
        ((:some opts) env x arr)))
    :par-enter
    (let [n (count (:bs (:fork tr)))]
      (bh/run-hops [(bh/outcome-hop ctx (:from tr) (:o tr))] 'in
                   #(arrival (vec (repeat n %))) mode 1))
    :par-move
    (let [{:keys [k step o fork]} tr
          after #(list 'clojure.core/assoc 'in k %)]
      (bh/run-hops [(bh/outcome-hop ctx step o)] (list 'clojure.core/nth 'in k)
                   (if (:joined tr)
                     #(arrival (joined-value (:e ctx) fork (:os tr) (:joined tr) (after %)))
                     #(arrival (after %)))
                   mode 1)))))

(defn- waiting-type
  "The type of a branch's value waiting at fork f's join, its member m having reached it
  on o: when every member's :ok goes on to a step whose type is a Tuple of one per member,
  the one of m; else Any.  Any type will do, as a branch's arrival must show it (J)."
  [e f carrier-of [m o]]
  (let [{:keys [members combine]} (get-in e [:behaviour-joins (:j f)])
        t (when (and (= :ok o) (not combine))
            (some-> (get-in (into {} (:behaviour-graph e)) [(:j f) :ok]) carrier-of))]
    (if (and (sequential? t) (= 'Tuple (first t)) (= (count members) (dec (count t))))
      (nth t (inc (.indexOf (vec members) m)))
      'Any)))

(defn carrier
  "The type of fork position pos's value, the Tuple of its branches': each step's type,
  at the join its waiting-type; nil when a step has none."
  [e carrier-of pos]
  (let [f (fork-of-pos (forks e) pos)
        ts (map #(if (symbol? %) (carrier-of %) (waiting-type e f carrier-of %)) (:cs pos))]
    (when (every? some? ts) (cons 'Tuple ts))))

(defn- branch-steps-of [pos] (keep-indexed (fn [i c] (when (symbol? c) [i c])) (:cs pos)))

(defn- all-of
  "The conjunction of tests ts, true for none."
  [ts]
  (let [ts (remove true? ts)]
    (cond (some false? ts) false
          (empty? ts) true
          (= 1 (count ts)) (first ts)
          :else (cons 'and ts))))

(defn- at-fork
  "Part k of a property's shape, f, at fork position pos of value x and the vars' map vm,
  the vars every branch shares."
  [{:keys [spec-ns e]} fs carrier-of k f [pos x vm]]
  (let [nth-of #(list 'clojure.core/nth x %)
        typed #(if (or (nil? %1) (iface/any?* %1)) true (iface/shape-test spec-ns %1 %2))]
    (case k
      (:P :Q :R) (f (focus-step (fork-of-pos fs pos) pos) (nth-of (:at pos)) vm)
      :T (typed (carrier e carrier-of pos) x)
      ;; J holds of every branch at a step, and a branch at the join has its type
      :J (all-of (concat (for [[i s] (branch-steps-of pos)] (f s (nth-of i) vm))
                         (for [[i c] (map-indexed vector (:cs pos)) :when (vector? c)]
                           (typed (waiting-type e (fork-of-pos fs pos) carrier-of c) (nth-of i)))))
      :nat (all-of (for [[i s] (branch-steps-of pos)] (f s (nth-of i) vm)))
      :m (list* 'clojure.core/+ 0 (for [[i s] (branch-steps-of pos)] (f s (nth-of i) vm))))))

(defn lift
  "The property's parts sh (writ.spec.liveness-rank/shape) over fork positions as well: P,
  Q and R read the branch that moved last; T is the Tuple type; J holds of every branch;
  the rank is the sum of the branches' (and a natural number when each is)."
  [ctx fs carrier-of sh]
  (reduce (fn [sh k]
            (if (contains? sh k)
              (update sh k (fn [f]
                             (fn [pos x & more]
                               (if (par? pos) (at-fork ctx fs carrier-of k f [pos x (first more)]) (apply f pos x more)))))
              sh))
          sh [:P :Q :R :T :J :m :nat]))
