(ns writ.spec-demo.quint-simple-auction-spec
  "quint's examples/solidity/SimpleAuction/SimpleAuction.qnt: bid, withdraw, auctionEnd
  and nextBlock, each an event, from fixInit.  The .qnt has no step and no invariant; its
  three tests, bidWithdrawTest, bidNoWithdrawTest and bidAuctionEndTest, pass, run by
  writ.run."
  (:require [writ.spec :refer [spec graph on]]
            [writ.spec-demo.quint-simple-auction :as a]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-simple-auction
  "Solidity's simple open auction."
  {:in {} :out {}})

(graph
  init    {:ready auction}
  auction {:bid auction, :withdraw auction, :contract-withdraw auction, :auction-end auction,
           :next-block auction})

(on auction
  {:bid               {:with {sender a/addrs value (nd/interval 0 a/max-uint)}
                       :when (fn [s {:keys [sender value]}] (a/can-bid? s sender value))
                       :by   (fn [s {:keys [sender value]}] (a/bid s sender value))}
   :withdraw          {:with {sender a/addrs}
                       :when (fn [s {:keys [sender]}] (a/can-withdraw? s sender))
                       :by   (fn [s {:keys [sender]}] (a/withdraw s sender))}
   :contract-withdraw {:with {sender a/contract-addrs balances (nd/maps-of a/addrs (nd/interval 0 1024))}
                       :when (fn [s {:keys [sender balances]}] (a/can-contract-withdraw? s sender balances))
                       :by   (fn [s {:keys [balances]}] (a/contract-withdraw s balances))}
   :auction-end       {:when (fn [s] (a/can-end? s))
                       :by   (fn [s] (a/auction-end s))}
   :next-block        {:with {next-time (fn [s] (nd/interval (inc (get-in s [:evm :block-time])) a/max-uint))}
                       :by   (fn [s {:keys [next-time]}] (a/next-block s next-time))}})
