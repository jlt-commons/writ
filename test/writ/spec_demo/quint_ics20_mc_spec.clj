(ns writ.spec-demo.quint-ics20-mc-spec
  "quint's examples/cosmos/ics20/ics20.qnt, module ics20Test, model checked within 2 moves
  (init's :ready, then one step), as quint's CI runs `quint verify --max-steps=1`:
  BalanceNonNegative is not broken within the bound."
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

(invariant balance-non-negative {ics20 s/balance-non-negative?})

(model-check {:max-steps 2})
