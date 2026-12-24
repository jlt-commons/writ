(ns writ.spec-demo.quint-tendermint-rounds-spec
  "quint-tendermint-spec's n4_f1 with no step bound, every run kept within rounds 0 and 1:
  the first bound at which a fork could be shaped, as two decisions need two rounds.
  372820 states, about 30 KB a state of store before writ-c7d.167 and out of a 4 GB heap
  then; WRIT_SLOW (quint-tendermint-test, n4-f1-within-rounds-0-and-1)."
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

(model-check {:constraint {system (fn [s] (every? #(<= (get-in s [:round %]) 1) (:corr t/n4-f1)))}
              :max-states 1000000 :max-heartbeats 2000000000 :timeout-ms 3600000})
