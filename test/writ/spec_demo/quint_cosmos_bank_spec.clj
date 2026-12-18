(ns writ.spec-demo.quint-cosmos-bank-spec
  "quint's examples/cosmos/bank/bankTest.qnt: step sends one denom, an amount from -10 to
  its supply, between any two addresses; here the amounts are -1, 1 and each balance.  totalSupplyInv (the balances of a denom
  add up to its supply) is violated: a send passes over the sender's denoms that are not
  positive, so a negative balance received before is dropped."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-cosmos-bank :as b]))

(spec writ.spec-demo.quint-cosmos-bank
  "Cosmos SDK's bank module sending coins."
  {:in {} :out {}})

(defn corner-amounts
  "The amounts the search draws."
  [s]
  (into #{-1 1} (mapcat vals (vals (:balances s)))))

(graph
  init {:ready bank}
  bank {:send bank})

(on bank
  {:send {:with {from b/addrs to b/addrs denom b/denoms amt (fn [s] (corner-amounts s))}
          :when (fn [s {:keys [denom amt]}] (<= -10 amt (get-in s [:supply denom])))
          :by   (fn [s {:keys [from to denom amt]}] (b/bank-send s from to {denom amt}))}})

(defn sum-for-denom
  "sumForDenom."
  [s denom]
  (reduce + 0 (keep #(get % denom) (vals (:balances s)))))

(invariant total-supply {bank (fn [s] (every? (fn [[d n]] (= n (sum-for-denom s d))) (:supply s)))})

(model-check {:max-steps 4 :max-states 100000})
