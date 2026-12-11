(ns writ.spec.behaviour-join
  "Through a join of a behaviour graph, for the laws that compose over it.

  A join hop starts where the steps `all` starts are started: it runs the
  step whose edge is the fork, tests its outcome and takes its value; runs
  each branch from that value to the step of the join it reaches, hop by
  hop; tests the join's outcome from those steps' results, as its
  combination gives it; and passes on what the join passes on.  So a step
  after a join composes from :in as any other does, and the order the
  branches run in does not matter: each runs on the same value.

  hop is a fn of a step and an outcome to the hop along that edge, its
  :run a fn of a result form to the test that it has the outcome and its
  :value a fn of a result form to what the step passes on."
  (:require [writ.spec.behaviour-graph :as bgraph]))

(defn branch-paths
  "The paths of e's graph from branch step b to the join's step m on its
  branch, each a vector of hops, b to m: at most max-paths and one, none
  coming to a step twice."
  [e hop b m max-paths]
  (let [graph (into {} (:behaviour-graph e))]
    (letfn [(go [s seen]
              (if (= s m)
                [[]]
                (for [[o t] (sort-by (comp str key) (get graph s))
                      :when (and (symbol? t) (not (contains? seen t)) (not (bgraph/join-step? t)))
                      p (go t (conj seen t))]
                  (vec (cons (assoc (hop s o) :to t) p)))))]
      (vec (take (inc max-paths) (go b #{b}))))))

(defn- and* [xs] (if (next xs) (cons 'and xs) (first xs)))

(defn- or* [xs] (if (next xs) (cons 'or xs) (first xs)))

(defn- combined-outcome
  "join-outcome for a join with combination comb."
  [graph hop members comb o]
  (let [is (fn [m oc r] ((:run (hop m oc)) r))]
    {:test (fn [rs] (or* (for [w (sort-by str (get comb o))]
                           (let [ts (for [[m oc r] (map vector members w rs) :when (keyword? oc)] (is m oc r))]
                             (if (seq ts) (and* ts) true)))))
     :value (fn [rs] (mapv (fn [m r] ((:value (hop m (first (keys (get graph m))))) r)) members rs))}))

(defn- default-outcome
  "join-outcome for a join with no combination: :ok when each step gives
  :ok, passing on their values; else the first other outcome, passing on
  that step's value."
  [graph hop members o]
  (let [is (fn [m oc r] ((:run (hop m oc)) r))]
    (if (= :ok o)
      {:test (fn [rs] (and* (map #(is %1 :ok %2) members rs)))
       :value (fn [rs] (mapv (fn [m r] ((:value (hop m :ok)) r)) members rs))}
      {:test (fn [rs] (or* (for [i (range (count members))
                                 :when (contains? (get graph (nth members i)) o)]
                             (and* (concat (map #(is %1 :ok %2) (take i members) (take i rs))
                                           [(is (nth members i) o (nth rs i))])))))
       :value (fn [rs] (reduce (fn [inner [m r]]
                                 (list 'if (list 'not (is m :ok r)) ((:value (hop m o)) r) inner))
                               nil (reverse (map vector members rs))))})))

(defn join-outcome
  "{:test f :value f}, fns of the forms of the joined steps' results, in
  the join's order: the test that join j of e gives outcome o, and what
  it then passes on."
  [e hop j o]
  (let [{:keys [members combine]} (get-in e [:behaviour-joins j])
        graph (into {} (:behaviour-graph e))]
    (if combine
      (combined-outcome graph hop members combine o)
      (default-outcome graph hop members o))))
