(ns writ.spec-demo.quint-leads
  "quint's testFixture/apalache/tlcLeadsTo.qnt (Apache-2.0, Copyright 2022 Informal
  Systems): a counter that cycles 0, 1, 2, 0, ..., its `step` a step's code.")

(defn- init [_] [:ready {:n 0}])

(defn- tick
  "quint's `step`: n' = (n + 1) % 3."
  [s]
  [:next (update s :n #(mod (inc %) 3))])
