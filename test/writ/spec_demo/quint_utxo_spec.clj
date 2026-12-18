(ns writ.spec-demo.quint-utxo-spec
  "quint's examples/cryptography/utxo/utxo.qnt: step transfers an amount from 1 to 100
  from one key to another.  constant_supply holds over every state the induction ranges
  over: those whose UTXOs add up to the supply and were all made by a transaction no later
  than the counter, so the next one's outputs are new."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-utxo :as u]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-utxo
  "UTXOs moved by signed transactions."
  {:in {} :out {}})

(defn token-supply
  "constant_supply's token_supply: the amounts of the UTXOs, by key."
  [utxos]
  (reduce + 0 (map :amount (vals utxos))))

(defn settle
  "s made one of the states the induction ranges over: the counter past every UTXO's
  transaction, and the first UTXO's amount making the supply up."
  [s]
  (let [utxos (:state s)
        ks (sort-by (juxt :txid :vout) (keys utxos))
        utxos (if (seq ks)
                (assoc-in utxos [(first ks) :amount] (- u/initial-supply (token-supply (dissoc utxos (first ks)))))
                u/genesis)]
    (assoc s :state utxos :tx-counter (max (:tx-counter s) (reduce max 0 (map :txid (keys utxos)))))))

(refine Value {:height Int :coinbase Int :amount Int :locking-code (Or "Alice" "Bob" "Charlie")})
(refine Utxos (Map {:txid Nat :vout Nat} Value))

(refine Ledger [s {:state Utxos :height Int :tx-counter Nat
                   :history (Vec {:sender String :receiver String :amount Int :height Int :success Bool})
                   :chain (Vec Utxos)}]
  (and (= u/initial-supply (token-supply (:state s)))
       (every? #(<= (:txid %) (:tx-counter s)) (keys (:state s))))
  {:build settle})

(graph
  init  {:ready chain}
  chain {:transfer chain})

(ann chain [Ledger -> Any])

(on chain
  {:transfer {:with {sender u/public-keys receiver u/public-keys amount (nd/interval 1 100)}
              :when (fn [_ {:keys [sender receiver]}] (not= sender receiver))
              :by   (fn [s {:keys [sender receiver amount]}] (u/transfer s sender receiver amount))}})

(invariant constant-supply {chain (fn [s] (= u/initial-supply (token-supply (:state s))))})
