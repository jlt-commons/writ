(ns writ.spec-demo.shared-crossing-spec
  "The shared crossing's invariant: across the light the tally changes,
  which the light's interface does not say, so the induction does not state the
  light's transition, and the invariant is unproved."
  (:require [writ.spec :refer [spec graph vars invariant]]))

(spec writ.spec-demo.shared-crossing
  {:in  {:n (Or -1 0 1 2)}
   :out {:crossed {:lane Int}, :waited Any}
   :entry run})

(graph
  arrive                     {:ok writ.spec-demo.tally-light}
  writ.spec-demo.tally-light {:green go, :red :waited}
  go                         {:ok :crossed})

(vars {seen Nat})

(invariant untouched (fn [_ v] (zero? (:seen v))))


