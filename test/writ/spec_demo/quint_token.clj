(ns writ.spec-demo.quint-token
  "Quint's token (quint/testFixture/veil/token.qnt, Apache 2.0, see NOTICE)
  in Clojure: a token passes between nodes :a and :b, and finish fires only
  when no node holds it, which never happens.  A run is a script of moves."
  (:require [writ.run :as run]))

(def ^:private holders (atom #{:a :b}))
(def ^:private stopped (atom false))

(defn- pick [{:keys [moves]}]
  (if (seq moves)
    (let [[act n m] (first moves)
          mv {:n n :m m :moves (vec (rest moves))}]
      (case act
        :pass [:pass mv]
        :finish [:finish mv]))
    [:stop {:moves []}]))

;; action pass(n, m): holders.contains(n)
(defn- pass [{:keys [n m] :as mv}]
  (if (contains? @holders n)
    (do (swap! holders #(conj (disj % n) m))
        [:ok mv])
    [:blocked mv]))

;; action finish: no node holds the token
(defn- finish [mv]
  (if (empty? @holders)
    (do (reset! stopped true)
        [:ok mv])
    [:blocked mv]))

(defn steps [moves]
  (run/run 'writ.spec-demo.quint-token nil {:moves moves}))
