(ns writ.spec-demo.two-layered-cache-spec
  "quint's TwoLayeredCache, model checked for runs of up to 10 steps, as `quint verify`
  (Apalache's default --max-steps 10) checks it: readAfterWrite and writeAfterWrite hold,
  as does the temporal property agreement, eventually L1 and L2 agree on the key.  quint
  reads an absent key with Map.get, which TLC refuses and Apalache gives some value: writ
  reads it as nil, so two empty layers agree."
  (:require [writ.spec :refer [spec graph on invariant model-check temporal]]
            [writ.spec-demo.two-layered-cache :as c]))

(spec writ.spec-demo.two-layered-cache
  "Write and read a value through two cache layers."
  {:in {} :out {}})

(graph
  init   {:ready system}
  system {:writes system, :reads system, :expires system})

(on system
  {:writes  {:when (fn [s] (c/room? s)) :by (fn [s] (c/write-cache s))}
   :reads   {:when (fn [s] (c/room? s)) :by (fn [s] (c/read-cache s))}
   :expires {:when (fn [s] (c/room? s)) :by (fn [s] (c/l1-expire s))}})

(defn- write? [e] (= :write (first e)))
(defn- read? [e] (= :read (first e)))

(defn- ordered
  "For every i < j of the history with (in? i) and (out? j), (rel vi vj)."
  [h in? out? rel]
  (every? (fn [j] (every? (fn [i] (or (not (in? (nth h i))) (not (out? (nth h j)))
                                      (rel (second (nth h i)) (second (nth h j)))))
                          (range j)))
          (range (count h))))

(invariant read-after-write {system (fn [s] (ordered (:history s) write? read? <=))})
(invariant write-after-write {system (fn [s] (ordered (:history s) write? write? <))})

(temporal agreement
  (eventually (fn [s] (= (get-in s [:l1 c/default-key]) (get-in s [:l2 c/default-key])))))

;; the move from `init` and 10 steps of quint's step
(model-check {:max-steps 11})
