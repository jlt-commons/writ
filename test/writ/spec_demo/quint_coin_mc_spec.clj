(ns writ.spec-demo.quint-coin-mc-spec
  "quint's examples/tutorials/coin.qnt model checked within 2 steps, the amounts drawn
  from {0 1 MAX_UINT}: totalSupplyDoesNotOverflowInv is violated, as the .qnt says the
  simulator finds: the minter mints MAX_UINT to one address and more to another, and the
  sum is past MAX_UINT though every balance is a uint."
  (:require [writ.spec :refer [spec graph on invariant ann refine model-check]]
            [writ.spec-demo.quint-coin :as c]))

(spec writ.spec-demo.quint-coin
  "A coin the minter mints and holders send."
  {:in {:minter (Or "null" "alice" "bob" "charlie" "eve")} :out {}})

(refine Addr (Or "null" "alice" "bob" "charlie" "eve"))
(refine Balances (Closed {"null" Int "alice" Int "bob" Int "charlie" Int "eve" Int}))

(graph
  init {:ready coin}
  coin {:mint coin, :send coin})

(ann uint? [Int -> Bool])
(ann coin [{:minter Addr :balances Balances} -> Any])

(on coin {:with {sender c/addrs receiver c/addrs amount #{0 1 c/max-uint}}}
  {:mint {:when (fn [s {:keys [sender receiver amount]}] (c/can-mint? s sender receiver amount))
          :by   (fn [s {:keys [receiver amount]}] (c/mint s receiver amount))}
   :send {:when (fn [s {:keys [sender receiver amount]}] (c/can-send? s sender receiver amount))
          :by   (fn [s {:keys [sender receiver amount]}] (c/send-coins s sender receiver amount))}})

(defn total-supply [s] (reduce + (vals (:balances s))))

(invariant balances-range {coin (fn [s] (every? c/uint? (vals (:balances s))))})

(invariant total-supply-fits {coin (fn [s] (c/uint? (total-supply s)))})

(model-check {:max-steps 3})
