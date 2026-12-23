(ns writ.spec-demo.quint-tendermint-n4-f2-spec
  "quint's examples/cosmos/tendermint/TendermintModels.qnt at n4_f2, where the faulty
  processes are a third or more of the 4 or 5: Agreement is violated, as the TLA+
  original's directory says it may be (cometbft spec/light-client/accountability README,
  Scenario 1) and the .qnt's observations say Apalache finds.  The search is
  quint-tendermint-spec's, Init drawing every faulty message, and a state constraint keeps
  it to both correct processes in round 3, whose proposer, p4, is faulty: a run it finds is a run of the spec."
  (:require [writ.spec :refer [spec graph invariant model-check]]
            [writ.spec-demo.quint-tendermint :as t]
            [writ.spec-demo.quint-tendermint-spec :as ts]))

(spec writ.spec-demo.quint-tendermint
  "One-shot Tendermint consensus, 2 correct processes and 2 Byzantine."
  {:in {} :out {}})

(graph
  init   {:ready start}
  start  {:init system}
  system {:insert-proposal system, :upon-proposal-in-propose system,
          :upon-proposal-in-propose-and-prevote system, :upon-quorum-of-prevotes-any system,
          :upon-proposal-in-prevote-or-commit-and-prevote system, :upon-quorum-of-precommits-any system,
          :upon-proposal-in-precommit-no-decision system, :on-timeout-propose system,
          :on-quorum-of-nil-prevotes system, :on-round-catchup system})

(ts/next-events writ.spec-demo.quint-tendermint/n4-f2)

(invariant agreement {system (fn [s] (t/agreement? t/n4-f2 s))})

(model-check {:constraint {system (fn [s] (t/only-in-round? 3 #{"p1" "p2"} #{} s))}})
