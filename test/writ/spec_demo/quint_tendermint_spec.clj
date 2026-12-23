(ns writ.spec-demo.quint-tendermint-spec
  "quint's examples/cosmos/tendermint/TendermintModels.qnt at n4_f1, which quint's CI
  verifies with --init=n4_f1::Init --step=n4_f1::Next --invariant=n4_f1::Agreement, by
  Apalache to its default 10 steps: Agreement, Validity and Accountability, model checked
  to the same 10 steps.

  The search runs the .qnt's actions as written, with three cuts that change no verdict of
  the three (quint-tendermint-test checks each):
  - the state is projected off the evidence vars and fired_action, which no guard and no
    other var's update reads, and which Agreement and Validity do not read; Accountability
    reads them only through a disjunct that needs 2 detectable faulty processes, of which
    n4_f1 has 1, so here it is Agreement;
  - Init draws every faulty message: the guards read the messages only through membership
    and counts at least a threshold, and the one forall (InsertProposal's) only a correct
    proposer's own, so every run from a smaller draw is a run from this one, step for step,
    over the same correct processes' vars;
  - the evidence draws of UponQuorumOfPrevotesAny, UponQuorumOfPrecommitsAny and
    OnRoundCatchup are the whole of the round's messages, which maximise the senders their
    guards count; the draws go only to the evidence.
  Unbounded, the search is out of reach (writ-c7d.150); the TLA+ original's directory
  records Apalache proving Agreement for MC_n4_f1 by its inductive invariant TypedInv."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-tendermint :as t]))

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

(def action-names
  "Next's ten actions, in the .qnt's order."
  [:insert-proposal :upon-proposal-in-propose :upon-proposal-in-propose-and-prevote
   :upon-quorum-of-prevotes-any :upon-proposal-in-prevote-or-commit-and-prevote
   :upon-quorum-of-precommits-any :upon-proposal-in-precommit-no-decision :on-timeout-propose
   :on-quorum-of-nil-prevotes :on-round-catchup])

(defmacro next-events
  "Init and Next at instance inst (a symbol naming one), as the `on` forms of a spec of
  this graph: Init's state, projected; Next's nondet p = oneOf(Corr), then any of its ten
  actions, each with the draws of its nondets it is enabled at (t/enabled-draws; the
  others give no state).  The expansion is data, read by writ as the spec's forms."
  [inst]
  (list 'do
        (list 'writ.spec/on 'start
              {:init {:by (list 'fn '[_] (list 'writ.spec-demo.quint-tendermint/project
                                               (list 'writ.spec-demo.quint-tendermint/full-init inst)))}})
        (list 'writ.spec/on 'system
              (into {} (for [n action-names]
                         [n {:with {'p (list :corr inst)
                                    'a (list 'fn '[s {:keys [p]}]
                                             (list 'writ.spec-demo.quint-tendermint/enabled-draws inst n 's 'p))}
                             :by (list 'fn '[s {:keys [p a]}]
                                       (list 'writ.spec-demo.quint-tendermint/take-action inst n 's 'p 'a))}])))))

(next-events writ.spec-demo.quint-tendermint/n4-f1)

(invariant agreement {system (fn [s] (t/agreement? t/n4-f1 s))})
(invariant validity {system (fn [s] (t/validity? t/n4-f1 s))})
(invariant accountability {system (fn [s] (t/accountability? t/n4-f1 s))})

(model-check {:max-steps 10 :max-heartbeats 50000000})
