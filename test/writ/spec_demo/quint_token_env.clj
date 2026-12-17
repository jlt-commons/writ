(ns writ.spec-demo.quint-token-env
  "Quint's token (quint/testFixture/veil/token.qnt, Apache-2.0, Copyright 2022 Informal
  Systems) as the environment drives it: its vars are atoms, `nodes` (quint's const) is
  the instance's set of nodes, which the first step is entered with, and pass and finish
  are guards over the vars and effects on them.")

;; var holders: Set[str]; var stopped: bool
(def holders (atom #{}))
(def stopped (atom false))

;; action init = all { holders' = nodes, stopped' = false }
(defn start [{:keys [nodes] :as v}]
  (reset! holders nodes)
  (reset! stopped false)
  [:ready v])

;; action pass(n, m) = all { holders.contains(n), holders' = holders.exclude(Set(n)).union(Set(m)) }
(defn can-pass? [n] (contains? @holders n))

(defn pass [v n m]
  (swap! holders #(conj (disj % n) m))
  v)

;; action finish = all { nodes.forall(n => not(holders.contains(n))), stopped' = true }
(defn can-finish? [nodes] (not-any? #(contains? @holders %) nodes))

(defn finish [v]
  (reset! stopped true)
  v)
