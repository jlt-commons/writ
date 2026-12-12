(ns writ.spec-demo.quint-counter
  "quint's testFixture/veil/counter.qnt (Apache-2.0, Copyright 2022 Informal Systems): a
  counter that grows without bound, driven by writ.run."
  (:require [writ.run :as run]))

(defn- init [_] [:ready {:n 0}])

(defn- step [s] [:next (update s :n inc)])

(defn count-up [x]
  (run/run 'writ.spec-demo.quint-counter nil x))
