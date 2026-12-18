(ns writ.spec-demo.quint-secret-santa-spec
  "quint's secret_santa.qnt with its `step`: the next Santa and the paper they draw are
  both nondet (an event's two draws), and once the bowl is empty the state stutters.
  everyone_gets_a_santa holds; `inv`, that after a good draw nobody is their own Santa,
  is violated: someone draws themselves and the next draw is fine."
  (:require [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-secret-santa :as ss]))

(spec writ.spec-demo.quint-secret-santa
  "Five people draw names from a bowl."
  {:in {} :out {}})

;; the other step variants' fns
(ann redraw [{:recipient (Map String String) :bowl (Set String) :last-draw Any :memory (Map String (Set String))} String String -> Any])
(ann restart [Any -> Any])

(graph
  init  {:ready draws}
  draws {:draw draws, :stutter draws})

(on draws
  {:draw    {:with {santa (fn [s] (ss/waiting s)) recipient (fn [s] (:bowl s))}
             :when (fn [s _] (seq (:bowl s)))
             :by   (fn [s {:keys [santa recipient]}] (ss/draw-recipient s santa recipient))}
   :stutter {:when (fn [s] (empty? (:bowl s)))}})

(defn no-self-santa?
  "no_person_is_self_santa."
  [s]
  (every? (fn [[santa r]] (not= santa r)) (:recipient s)))

(invariant everyone-gets-a-santa
  {draws (fn [s] (or (seq (:bowl s)) (= ss/participants (set (vals (:recipient s))))))})

(invariant inv {draws (fn [s] (or (not= :ok (:last-draw s)) (no-self-santa? s)))})

(model-check {})
