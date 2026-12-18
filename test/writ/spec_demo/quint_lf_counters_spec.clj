(ns writ.spec-demo.quint-lf-counters-spec
  "quint's examples/language-features/counters.qnt: step is `any` of OnEven, OnDivByThree
  and OnPositive, one event each.  passingTest's assertion, n > 0 after any number of
  steps, holds over the unbounded states, proved by induction.  run4's, n < 5, is in
  quint-lf-counters-mc-spec."
  (:require [writ.spec :refer [spec graph on invariant ann]]
            [writ.spec-demo.quint-lf-counters :as c]))

(spec writ.spec-demo.quint-lf-counters
  "A counter halved, doubled and incremented."
  {:in {} :out {}})

(graph
  init    {:ready counter}
  counter {:on-even counter, :on-div-by-three counter, :on-positive counter})

(ann counter [{:n Int} -> Any])

(on counter
  {:on-even         {:when (fn [s] (c/on-even? s))         :by (fn [s] (c/on-even s))}
   :on-div-by-three {:when (fn [s] (c/on-div-by-three? s)) :by (fn [s] (c/on-div-by-three s))}
   :on-positive     {:when (fn [s] (c/on-positive? s))     :by (fn [s] (c/on-positive s))}})

(invariant positive {counter (fn [s] (pos? (:n s)))})
