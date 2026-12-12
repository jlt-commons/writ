(ns writ.spec-demo.dining-philosophers-live-spec
  "quint's examples/classic/distributed/DiningPhilosophers/DiningPhilosophers5.qnt
  (Apache-2.0, Copyright 2022 Informal Systems), its temporal properties at N = 5.
  Dijkstra's solution picks both forks at once, so DeadlockCondition (every philosopher
  hungry, none able to pick both) is never reached: DeadlockProperty, eventually reaching
  it, fails, and DeadlockFreedom, under the weak fairness of `step`, holds.
  LivelockFreedom, `not(always(states.get(p) == Hungry))` for each p, holds at the first
  state, where every philosopher thinks; one property per philosopher."
  (:require [writ.spec :refer [spec graph on fair temporal]]
            [writ.spec-demo.dining-philosophers :as dp]))

(spec writ.spec-demo.dining-philosophers
  "Five philosophers share five forks."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:become-hungry system, :pick-both-forks system, :eat system, :release-forks system})

(on system {:with {p dp/philosophers}}
  {:become-hungry   {:when (fn [s {:keys [p]}] (dp/can-become-hungry? s p))   :by (fn [s {:keys [p]}] (dp/become-hungry s p))}
   :pick-both-forks {:when (fn [s {:keys [p]}] (dp/can-pick-both-forks? s p)) :by (fn [s {:keys [p]}] (dp/pick-both-forks s p))}
   :eat             {:when (fn [s {:keys [p]}] (dp/can-eat-now? s p))         :by (fn [s {:keys [p]}] (dp/eat s p))}
   :release-forks   {:when (fn [s {:keys [p]}] (dp/can-release-forks? s p))   :by (fn [s {:keys [p]}] (dp/release-forks s p))}})

;; quint's init is a state, writ's `init` a step, fair so that it runs
(fair :weak init)

(defn deadlocked?
  "quint's DeadlockCondition: every philosopher hungry and none able to pick both forks."
  [{:keys [forks states]}]
  (and (every? #(= :hungry (states %)) dp/philosophers)
       (every? (fn [p] (or (contains? forks p) (contains? forks (mod (inc p) dp/n)))) dp/philosophers)))

(defn hungry? [s p] (= :hungry (get-in s [:states p])))

;; quint's DeadlockProperty, eventually(DeadlockCondition), with no fairness
(temporal deadlock-property (eventually (fn [s] (deadlocked? s))))

;; weakFair(step, vars) implies always(eventually(not(DeadlockCondition)))
(temporal deadlock-freedom
  (always (eventually (fn [s] (not (deadlocked? s)))))
  :fair [[:weak (or :become-hungry :pick-both-forks :eat :release-forks)]])

;; weakFair(step, vars) implies not(always(states.get(p) == Hungry)), that is
;; eventually(states.get(p) != Hungry), for each p
(temporal livelock-freedom-0 (eventually (fn [s] (not (hungry? s 0))))
  :fair [[:weak (or :become-hungry :pick-both-forks :eat :release-forks)]])
(temporal livelock-freedom-1 (eventually (fn [s] (not (hungry? s 1))))
  :fair [[:weak (or :become-hungry :pick-both-forks :eat :release-forks)]])
(temporal livelock-freedom-2 (eventually (fn [s] (not (hungry? s 2))))
  :fair [[:weak (or :become-hungry :pick-both-forks :eat :release-forks)]])
(temporal livelock-freedom-3 (eventually (fn [s] (not (hungry? s 3))))
  :fair [[:weak (or :become-hungry :pick-both-forks :eat :release-forks)]])
(temporal livelock-freedom-4 (eventually (fn [s] (not (hungry? s 4))))
  :fair [[:weak (or :become-hungry :pick-both-forks :eat :release-forks)]])
