(ns writ.spec-demo.action-rare-reset-spec
  "A counter Inc raises to 3 and Reset sets back to 0, Inc weakly fair.  Reset may undo
  every Inc, so x need never reach 3 (from any x, the first state at the counter itself so
  that its type is every state's); but once Reset changes x no more, ◇□[x' = x + 1]_x,
  Inc does: ◇□[A]_v → ◇(x = 3), and → □◇(x = 3), each proved by the rank 3 - x over the
  steps that meet [A]_x (writ-c7d.52)."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Count up to 3, unless reset."
  {:in {:x (Or 0 1 2 3)} :out {}})

(graph
  system {:inc system, :reset system})

(on system
  {:inc   {:when (fn [s] (a/below-3? s)) :by (fn [s] (a/inc-x s))}
   :reset {:by (fn [s] (a/reset-x s))}})

;; WF_x(Inc) => (<>[][x' = x + 1]_x => <>(x = 3))
(temporal reaches-three
  (=> (eventually (always-action (fn [s t] (= (:x t) (inc (:x s)))) :keep [:x]))
      (eventually (fn [s] (= 3 (:x s)))))
  :fair [[:weak :inc]]
  :rank (fn [s] (- 3 (:x s))))

;; WF_x(Inc) => (<>[][x' = x + 1]_x => []<>(x = 3))
(temporal three-recurs
  (=> (eventually (always-action (fn [s t] (= (:x t) (inc (:x s)))) :keep [:x]))
      (infinitely-often (fn [s] (= 3 (:x s)))))
  :fair [[:weak :inc]]
  :rank (fn [s] (- 3 (:x s))))

;; WF_x(Inc) => <>(x = 3): Inc, Reset, Inc, Reset, ...
(temporal reaches-three-without-premise-violated
  (eventually (fn [s] (= 3 (:x s))))
  :fair [[:weak :inc]])
