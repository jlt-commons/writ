(ns writ.spec-demo.quint-counters
  "Small counters of quint's testFixture (Apache-2.0, Copyright 2022 Informal Systems):
  apalache/violateOnFive.qnt, apalache/deadlock.qnt, simulator/properties.qnt and the
  escaped-name module of integration-tests/veil.md.  Each module has one var n; the state
  is n.")

(defn- from-one
  "violateOnFive's, deadlock's and escapedName's `init`: n' = 1."
  [_]
  [:ready 1])

(defn- from-zero
  "properties' `init`: n' = 0."
  [_]
  [:ready 0])

(defn up
  "n' = n + 1."
  [n]
  (inc n))

(defn up-to-four
  "properties' `step`: if (n < 4) n' = n + 1 else n' = n."
  [n]
  (if (< n 4) (inc n) n))
