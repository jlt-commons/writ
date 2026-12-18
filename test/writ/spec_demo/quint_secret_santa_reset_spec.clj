(ns writ.spec-demo.quint-secret-santa-reset-spec
  "quint's secret_santa.qnt with step_with_reset: after a bad draw everyone starts over
  (quint's `init` as a step).  `inv` and safe_from_memorizers hold, as the .qnt says
  (`quint run --step=step_with_reset --invariants inv safe_from_memorizers`)."
  (:require [clojure.set :as set]
            [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-secret-santa :as ss]))

(spec writ.spec-demo.quint-secret-santa
  "Five people draw names from a bowl, and start over when one gets themselves."
  {:in {} :out {}})

;; the other step variants' fns
(ann redraw [{:recipient (Map String String) :bowl (Set String) :last-draw Any :memory (Map String (Set String))} String String -> Any])
(ann restart [Any -> Any])

(graph
  init  {:ready draws}
  draws {:draw draws, :stutter draws, :reset draws})

(on draws
  {:draw    {:with {santa (fn [s] (ss/waiting s)) recipient (fn [s] (:bowl s))}
             :when (fn [s _] (and (= :ok (:last-draw s)) (seq (:bowl s))))
             :by   (fn [s {:keys [santa recipient]}] (ss/draw-recipient s santa recipient))}
   :stutter {:when (fn [s] (and (= :ok (:last-draw s)) (empty? (:bowl s))))}
   :reset   {:when (fn [s] (not= :ok (:last-draw s)))
             :by   (fn [s] (ss/restart s))}})

(defn no-self-santa? [s] (every? (fn [[santa r]] (not= santa r)) (:recipient s)))

(defn finds-out-a-santa? [s]
  (boolean (some (fn [p] (when-let [m (get-in s [:memory p])]
                           (= 1 (count (set/difference ss/participants m)))))
                 ss/participants)))

(invariant everyone-gets-a-santa
  {draws (fn [s] (or (seq (:bowl s)) (= ss/participants (set (vals (:recipient s))))))})

(invariant inv {draws (fn [s] (or (not= :ok (:last-draw s)) (no-self-santa? s)))})

(invariant safe-from-memorizers {draws (fn [s] (not (finds-out-a-santa? s)))})

(model-check {})
