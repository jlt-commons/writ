(ns writ.spec-demo.quint-eventually
  "quint's testFixture/apalache/temporalTest.qnt (Apache-2.0, Copyright 2022 Informal
  Systems): a counter that cycles 1, 2, 3, 4, 5, 1, ..., its `step` a step's code.")

(defn- init
  "quint's `init`: n' = 1."
  [_]
  [:ready {:n 1}])

(defn- tick
  "quint's `step`: n' = if (n == 5) 1 else n + 1."
  [s]
  [:next (update s :n #(if (= 5 %) 1 (inc %)))])
