(ns writ.spec-demo.quint-ics20-bad-spec
  "quint's examples/cosmos/ics20/ics20.qnt, module ics20Test, model checked within 2 moves
  (init's :ready, then one step), with a false law of BalanceNonNegative's shape: no user's ATOM balance drops
  below what init gives them.  It is violated in one step: alice sends."
  (:require [writ.spec :refer [spec graph invariant model-check]]
            [writ.spec-demo.quint-ics20 :as i]
            [writ.spec-demo.quint-ics20-spec :as s]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-ics20
  "ICS-20 fungible token transfer between three chains."
  {:in {} :out {}})

(graph
  init {:ready ics20}
  ics20 {:send-packet ics20, :receive-packet ics20, :timeout-packet ics20, :receive-ack ics20, :receive-timeout ics20})

(s/step-events)

(invariant balance-at-least-initial
  {ics20 (fn [st] (every? (fn [chain]
                            (every? (fn [addr] (<= (s/get-balance-in i/initial chain addr i/atom-denom)
                                                   (s/get-balance-in st chain addr i/atom-denom)))
                                    i/user-accounts))
                          i/chains))})

(model-check {:max-steps 2})
