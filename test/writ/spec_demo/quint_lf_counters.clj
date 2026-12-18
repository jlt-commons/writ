(ns writ.spec-demo.quint-lf-counters
  "quint's examples/language-features/counters.qnt (Apache-2.0, Copyright 2022 Informal
  Systems): n starts at 1 and three actions, not mutually exclusive, move it.  The state
  is {:n n}.")

(defn- init
  "quint's `init`: n' = 1."
  [_]
  [:ready {:n 1}])

(defn on-even? [{:keys [n]}] (zero? (mod n 2)))
(defn on-even [{:keys [n]}] {:n (quot n 2)})

(defn on-div-by-three? [{:keys [n]}] (zero? (mod n 3)))
(defn on-div-by-three [{:keys [n]}] {:n (* 2 n)})

(defn on-positive? [{:keys [n]}] (pos? n))
(defn on-positive [{:keys [n]}] {:n (inc n)})
