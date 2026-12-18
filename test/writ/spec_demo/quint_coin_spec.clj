(ns writ.spec-demo.quint-coin-spec
  "quint's examples/tutorials/coin.qnt: balancesRangeInv (every balance a uint) holds, by
  induction over every balance of its type.  quint's step draws the amount from 0 to
  MAX_UINT; here from {0 1 MAX_UINT}, the amounts at the bounds.  totalSupplyDoesNotOverflowInv
  is in quint-coin-mc-spec."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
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

(invariant balances-range {coin (fn [s] (every? c/uint? (vals (:balances s))))})
