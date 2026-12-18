(ns writ.spec-demo.quint-lf-counters-mc-spec
  "quint's examples/language-features/counters.qnt model checked within run4's ten steps:
  its assertion n < 5 is violated (quint#1941: `quint test` reports run4 failing), the
  shortest run 1, 2, 3, 6."
  (:require [writ.spec :refer [spec graph on invariant ann model-check]]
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

(invariant below-five {counter (fn [s] (< (:n s) 5))})

(model-check {:max-steps 10})
