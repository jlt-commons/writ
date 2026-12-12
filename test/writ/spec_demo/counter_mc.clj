(ns writ.spec-demo.counter-mc
  "quint's testFixture/veil/counter.qnt (Apache-2.0, Copyright 2022 Informal Systems): a
  counter that grows without bound.")

(defn- init
  "quint's `init`: n' = 0."
  [_]
  [:ready 0])

(defn step
  "quint's `step`: n' = n + 1."
  [n]
  (inc n))

