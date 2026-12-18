(ns writ.spec-demo.quint-utxo-mc-spec
  "quint's examples/cryptography/utxo/utxo.qnt with the amounts drawn from {1 50 100}:
  within 2 steps constant_supply holds in every state, and the observation
  bad_supply_changes (the supply summed over the set of UTXO values, which merges two
  equal ones) is reached in two: Alice sends Bob 50 twice."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-utxo :as u]))

(spec writ.spec-demo.quint-utxo
  "UTXOs moved by signed transactions."
  {:in {} :out {}})

(defn token-supply
  "constant_supply's token_supply: the amounts of the UTXOs, by key."
  [utxos]
  (reduce + 0 (map :amount (vals utxos))))

(defn token-supply-bad
  "bad_supply_changes' token_supply_bad: the amounts of the set of UTXO values."
  [utxos]
  (reduce + 0 (map :amount (set (vals utxos)))))

(graph
  init  {:ready chain}
  chain {:transfer chain})

(on chain
  {:transfer {:with {sender u/public-keys receiver u/public-keys amount #{1 50 100}}
              :when (fn [_ {:keys [sender receiver]}] (not= sender receiver))
              :by   (fn [s {:keys [sender receiver amount]}] (u/transfer s sender receiver amount))}})

(invariant constant-supply {chain (fn [s] (= u/initial-supply (token-supply (:state s))))})

(model-check {:max-steps 3})
