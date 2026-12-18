(ns writ.spec-demo.quint-ics20-bank-spec
  "quint's examples/cosmos/ics20/bank.qnt, module bankTests: step draws two addresses, a
  denomination and any integer, then burns, mints or transfers; here the integer is at a
  corner of the balances.
  NonExistantAccountsOrCoinsAreZero and BalanceNonNegative hold over every state of their
  type, by induction."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-ics20-bank :as b]))

(spec writ.spec-demo.quint-ics20-bank
  "ICS-020's bank module."
  {:in {} :out {}})

(def addresses #{"alice" "bob" "charlie"})
(def denoms #{{:base-denom "atom" :path []} {:base-denom "eth" :path []} {:base-denom "osmo" :path []}})

(defn balance-of
  "getBalance of getBalances."
  [s addr denom]
  (get (get (:state s) addr {}) denom 0))

(refine Denom {:base-denom (Or "atom" "eth" "osmo") :path (Vec {:port String :channel String})})
(refine Accounts (Closed {"alice" (Map Denom Int) "bob" (Map Denom Int) "charlie" (Map Denom Int)}))

(graph
  init {:ready bank}
  bank {:burn bank, :mint bank, :transfer bank})

(ann bank [{:state Accounts :error Bool} -> Any])

(defn amount
  "The amount drawn: quint draws any integer, which an obligation cannot range over yet
  (writ-c7d.142), so here it is at a corner, the sender's balance or 0, and one either
  side."
  [s {:keys [addr-a denom from-balance delta]}]
  (+ delta (if from-balance (balance-of s addr-a denom) 0)))

(on bank {:with {addr-a addresses addr-b addresses denom denoms from-balance #{true false} delta #{-1 0 1}}}
  {:burn     {:by (fn [s {:keys [addr-a denom] :as p}] (b/burn s addr-a denom (amount s p)))}
   :mint     {:by (fn [s {:keys [addr-a denom] :as p}] (b/mint s addr-a denom (amount s p)))}
   :transfer {:by (fn [s {:keys [addr-a addr-b denom] :as p}] (b/transfer s addr-a addr-b denom (amount s p)))}})

(invariant non-existant-accounts-or-coins-are-zero
  {bank (fn [s] (every? (fn [addr]
                          (every? (fn [denom]
                                    (or (and (contains? (:state s) addr) (contains? (get (:state s) addr) denom))
                                        (= 0 (balance-of s addr denom))))
                                  denoms))
                        addresses))})

(invariant balance-non-negative
  {bank (fn [s] (or (:error s)
                    (every? (fn [addr] (every? (fn [denom] (<= 0 (balance-of s addr denom))) denoms))
                            addresses)))})

