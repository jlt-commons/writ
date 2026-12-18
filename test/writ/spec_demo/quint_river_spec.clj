(ns writ.spec-demo.quint-river-spec
  "quint's examples/puzzles/river/river.qnt: four events, the two embarks drawing who
  boards from a set computed from the state (quint's nondet over a filtered powerset; an
  empty draw or a false guard disables the event).  safety and consistency hold in every
  reachable state; the observation `solved` is reached, and the shortest run to it is the
  puzzle's seven-crossing solution."
  (:require [clojure.set :as set]
            [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-river :as r]))

(spec writ.spec-demo.quint-river
  "Carry a wolf, a goat and a cabbage across a river."
  {:in {} :out {}})

(graph
  init  {:ready river}
  river {:embark-origin river, :disembark-destination river,
         :embark-destination river, :disembark-origin river})

(on river
  {:embark-origin
   {:with {who (fn [s] (r/boardings (:origin s)))}
    :when (fn [s {:keys [who]}] (and (contains? (:origin s) "farmer")
                                     (r/safe? (set/difference (:origin s) who))))
    :by   (fn [s {:keys [who]}] (r/embark s :origin who))}
   :disembark-destination
   {:when (fn [s] (contains? (:boat s) "farmer"))
    :by   (fn [s] (r/disembark s :destination))}
   :embark-destination
   {:with {who (fn [s] (r/boardings (:destination s)))}
    :when (fn [s {:keys [who]}] (and (contains? (:destination s) "farmer")
                                     (r/safe? (set/difference (:destination s) who))))
    :by   (fn [s {:keys [who]}] (r/embark s :destination who))}
   :disembark-origin
   {:when (fn [s] (contains? (:boat s) "farmer"))
    :by   (fn [s] (r/disembark s :origin))}})

(invariant safety {river (fn [s] (and (r/safe? (:origin s)) (r/safe? (:boat s)) (r/safe? (:destination s))))})

(invariant consistency {river (fn [s] (and (empty? (set/intersection (:origin s) (:destination s)))
                                           (empty? (set/intersection (:origin s) (:boat s)))
                                           (empty? (set/intersection (:boat s) (:destination s)))))})

;; the observation `solved` (origin and boat empty) is searched for as a goal
;; (writ.quint-games-test)

(model-check {})
