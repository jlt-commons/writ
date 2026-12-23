(ns writ.spec-demo.quint-tendermint-bound-spec
  "quint's examples/cosmos/tendermint/TendermintModels.qnt at n4_f1, quint-tendermint-spec's
  search to quint's bound, Init and 10 steps of Next, as quint's CI verifies Agreement
  (Apalache's default --max-steps 10): Agreement, Validity and Accountability.  About 2
  minutes, so under WRIT_SLOW; quint-tendermint-spec stops 2 steps short."
  (:require [writ.spec :refer [spec graph invariant model-check]]
            [writ.spec-demo.quint-tendermint :as t]
            [writ.spec-demo.quint-tendermint-spec :as ts]))

(spec writ.spec-demo.quint-tendermint
  "One-shot Tendermint consensus, 3 correct processes and 1 Byzantine."
  {:in {} :out {}})

(graph
  init   {:ready start}
  start  {:init system}
  system {:insert-proposal system, :upon-proposal-in-propose system,
          :upon-proposal-in-propose-and-prevote system, :upon-quorum-of-prevotes-any system,
          :upon-proposal-in-prevote-or-commit-and-prevote system, :upon-quorum-of-precommits-any system,
          :upon-proposal-in-precommit-no-decision system, :on-timeout-propose system,
          :on-quorum-of-nil-prevotes system, :on-round-catchup system})

(ts/next-events writ.spec-demo.quint-tendermint/n4-f1)

(invariant agreement {system (fn [s] (t/agreement? t/n4-f1 s))})
(invariant validity {system (fn [s] (t/validity? t/n4-f1 s))})
(invariant accountability {system (fn [s] (t/accountability? t/n4-f1 s))})

(model-check {:max-steps 12 :max-heartbeats 50000000})
