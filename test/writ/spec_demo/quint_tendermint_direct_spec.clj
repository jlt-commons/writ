(ns writ.spec-demo.quint-tendermint-direct-spec
  "quint-tendermint-spec's search with each action called directly (quint-tendermint-spec's
  direct-events, as quint-tendermint-validity-spec has them): the same states, to the same
  bound, as through next-events' map of fns."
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

(def init-value
  "Init, projected, every faulty message drawn."
  (t/project (t/full-init t/n4-f1)))

(ts/direct-events writ.spec-demo.quint-tendermint/n4-f1 init-value)

(invariant agreement {system (fn [s] (t/agreement? t/n4-f1 s))})
(invariant validity {system (fn [s] (t/validity? t/n4-f1 s))})
(invariant accountability {system (fn [s] (t/accountability? t/n4-f1 s))})

(model-check {:max-steps 10 :max-heartbeats 50000000})
