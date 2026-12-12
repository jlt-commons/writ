(ns writ.spec-demo.quint-fairness
  "quint's testFixture/veil/fairness.qnt (Apache-2.0, Copyright 2022 Informal Systems):
  `finish` sets done, `noop` changes nothing.")

(defn finishing? [s] (not (:done s)))
(defn finish [s] (assoc s :done true))
(defn done? [s] (true? (:done s)))
