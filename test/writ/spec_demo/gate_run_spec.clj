(ns writ.spec-demo.gate-run-spec
  "A behaviour spec of code with no fn per step: each step is a state of
  the gate, and `turn`, named by :step, moves it from one to the next."
  (:require [writ.spec :refer [spec graph step refine]]))

(spec writ.spec-demo.gate-run
  "Let a gate take its coins, one push each."
  {:in   {:phase Start, :coins Nat, :pushes Nat}
   :out  {:done Any}
   :step turn})

(refine Start [k Keyword] (= :locked k))

(graph
  locked   {:coin unlocked, :empty :done}
  unlocked {:push locked})

(step locked (fn [s] (= :locked (:phase s))))
(step unlocked (fn [s] (= :unlocked (:phase s))))
