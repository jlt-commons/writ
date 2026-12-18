(ns writ.spec-demo.quint-utxo
  "quint's examples/cryptography/utxo/utxo.qnt (Apache-2.0, Copyright 2025 Informal
  Systems; Josef Widder): unspent transaction outputs.  A UTXO set maps {:txid :vout} to
  {:height :coinbase :amount :locking-code}.  The state is {:state utxos :height
  :tx-counter :history [record ..] :chain [utxos ..]}, the .qnt's five vars.")

(def initial-supply 100)

(def public-keys #{"Alice" "Bob" "Charlie"})

(defn- user-utxo-set
  "user_utxo_set: the UTXOs key locks."
  [key cs]
  (into {} (filter (fn [[_ v]] (= key (:locking-code v)))) cs))

(defn- user-balance
  "user_balance."
  [key cs]
  (reduce + 0 (map :amount (vals (user-utxo-set key cs)))))

(defn- compute-input
  "compute_input: key's UTXOs, each left out in turn while what is left still covers
  amount (in quint's order of the keys)."
  [key cs amount]
  (let [mine (user-utxo-set key cs)]
    (reduce (fn [acc k]
              (let [without (dissoc acc k)]
                (if (>= (user-balance key without) amount) without acc)))
            mine
            (sort-by (juxt :txid :vout) (keys mine)))))

(defn- compute-output
  "compute_output."
  [input sender receiver amount height id]
  (let [input-sum (user-balance sender input)]
    (if (or (some #(not= sender (:locking-code %)) (vals input)) (< input-sum amount))
      {}
      (let [receiver-value {:height height :coinbase -1 :amount amount :locking-code receiver}]
        (if (= 0 (- input-sum amount))
          {{:txid id :vout 0} receiver-value}
          {{:txid id :vout 0} receiver-value
           {:txid id :vout 2} {:height height :coinbase -1 :amount (- input-sum amount) :locking-code sender}})))))

(defn- verify-signatures
  "verify_signatures."
  [tx]
  (and (= (set (keys (:input tx))) (set (keys (:s tx))))
       (every? (fn [[k v]] (= (get-in tx [:s k]) (:locking-code v))) (:input tx))))

(defn- input-contained-in-chain
  "input_contained_in_chain."
  [tx chain-state]
  (every? (fn [[k v]] (and (contains? chain-state k) (= v (get chain-state k)))) (:input tx)))

(defn- execute-tx
  "execute_tx."
  [chain-state tx height id]
  (if (or (not (verify-signatures tx)) (not (input-contained-in-chain tx chain-state)))
    chain-state
    (let [output (compute-output (:input tx) (:remainder-address tx) (:receiver tx) (:amount tx) height id)]
      (if (= {} output)
        chain-state
        (merge (apply dissoc chain-state (keys (:input tx))) output)))))

(def genesis {{:txid 0 :vout 0} {:height 0 :coinbase 0 :amount 100 :locking-code "Alice"}})

(defn- init
  "quint's `init`: Alice has 100 tokens, no one else has anything."
  [_]
  [:ready {:state genesis :height 0 :tx-counter 0 :history [] :chain [genesis]}])

(defn transfer
  "transfer: the wallet picks the inputs and signs them, and the chain runs the tx."
  [s sender receiver amount]
  (let [{:keys [state height tx-counter]} s
        input (compute-input sender state amount)
        tx {:input input
            :s (into {} (for [k (keys input)] [k (:locking-code (get state k))]))
            :receiver receiver :remainder-address sender :amount amount}
        new-state (execute-tx state tx height (inc tx-counter))]
    {:state new-state
     :height height
     :tx-counter (inc tx-counter)
     :history (conj (:history s) {:sender sender :receiver receiver :amount amount :height height
                                  :success (not= state new-state)})
     :chain (conj (:chain s) new-state)}))
