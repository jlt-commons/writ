(ns writ.spec-demo.action-notes-spec
  "actionProperties.qnt's module notes: Machine counts x round 0, 1, 2 and makes it
  safe, World makes it unsafe.  rareWorldResilient, <>[][World => safe']_vars => []<>safe,
  holds under Machine's weak fairness; rareWorldResilientViolated, the same without it,
  does not: World runs once and the behaviour stutters, unsafe, forever.
  machineInfinitelyOften, []<><<Machine>>_x, holds under Machine's weak fairness;
  machineInfinitelyOftenViolated, the same without it, does not: the behaviour may
  stutter, or take World, forever."
  (:require [writ.spec :refer [spec graph ann on fair temporal same]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A machine the world interrupts."
  {:in {:x (Or 0) :safe (Or true)} :out {}})

(graph
  init   {:begin system}
  system {:machine system, :world system})

(fair :weak :begin)

(on init {:begin {}})

(ann system [{:x (Or 0 1 2) :safe Bool} -> Any])

(on system
  {:machine {:by (fn [s] (a/notes-machine s))}
   :world   {:by (fn [s] (a/notes-world s))}})

;; WF_vars(Machine) => (<>[][World => safe']_vars => []<>safe)
(temporal rare-world-resilient
  (=> (eventually (always-action (fn [s t] (or (not (a/notes-world? s t)) (:safe t))) :keep [:x :safe]))
      (infinitely-often (fn [s] (:safe s))))
  :fair [[:weak :machine]])

;; <>[][World => safe']_vars => []<>safe
(temporal rare-world-resilient-violated
  (=> (eventually (always-action (fn [s t] (or (not (a/notes-world? s t)) (:safe t))) :keep [:x :safe]))
      (infinitely-often (fn [s] (:safe s)))))
;; WF_vars(Machine) => []<><<Machine>>_x, by rank 0 past init: Machine is not enabled at
;; init, a wait step :begin leaves under its own fairness (writ-c7d.58)
(temporal machine-infinitely-often
  (always (eventually (must-change (fn [s t] (same t (a/notes-machine s))) [:x])))
  :fair [[:weak :machine]]
  :via :machine
  :rank (fn [s] 0))

;; []<><<Machine>>_x
(temporal machine-infinitely-often-violated
  (always (eventually (must-change (fn [s t] (same t (a/notes-machine s))) [:x]))))
