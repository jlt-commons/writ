(ns writ.spec-demo.quint-tendermint-validity-spec
  "quint's examples/cosmos/tendermint/TendermintModels.qnt at n4_f1: Validity, inductive by
  test over every state of its type, not only those Init's draws reach.  Every action keeps
  the decisions but UponProposalInPrecommitNoDecision, which decides a v Next draws from
  ValidValues; so this holds for every draw of Init's faulty messages and of the evidence
  (the state is projected off the evidence, which no guard reads).  decides-v0 is a false
  law of its shape, refused: UponProposalInPrecommitNoDecision may decide v1."
  (:require [writ.spec :refer [spec graph invariant refine ann]]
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

;; the state, projected: every value of each var's type, not only those Init's draws reach
(refine Proc (Or "p1" "p2" "p3" "p4"))
(refine Value (Or "v0" "v1" "v2" "None"))
(refine Step (Or "propose" "prevote" "precommit" "decided"))
(refine Round (Or 0 1 2 3 4))
(refine RoundOrNil (Or -1 0 1 2 3 4))
(refine Propose (Closed {:src Proc :round Round :proposal Value :valid-round RoundOrNil}))
(refine Pre (Closed {:src Proc :round Round :id Value}))
(refine ByProc-Round (Closed {"p1" Round "p2" Round "p3" Round}))
(refine ByProc-RoundOrNil (Closed {"p1" RoundOrNil "p2" RoundOrNil "p3" RoundOrNil}))
(refine ByProc-Step (Closed {"p1" Step "p2" Step "p3" Step}))
(refine ByProc-Value (Closed {"p1" Value "p2" Value "p3" Value}))
(refine ByRound-Propose (Closed {0 (Set Propose) 1 (Set Propose) 2 (Set Propose) 3 (Set Propose) 4 (Set Propose)}))
(refine ByRound-Pre (Closed {0 (Set Pre) 1 (Set Pre) 2 (Set Pre) 3 (Set Pre) 4 (Set Pre)}))
(refine State (Closed {:round ByProc-Round :step ByProc-Step :decision ByProc-Value
               :locked-value ByProc-Value :locked-round ByProc-RoundOrNil
               :valid-value ByProc-Value :valid-round ByProc-RoundOrNil
               :msgs-propose ByRound-Propose :msgs-prevote ByRound-Pre :msgs-precommit ByRound-Pre}))

(ann system [State -> Any])

(def init-value
  "Init, projected, every faulty message drawn: a constant of type State."
  (t/project (t/full-init t/n4-f1)))

;; Next's actions, each called directly (ts/direct-events): the translator models the call,
;; not a fn taken out of a map
(ts/direct-events writ.spec-demo.quint-tendermint/n4-f1 init-value)

(invariant validity {system (fn [s] (t/validity? t/n4-f1 s))})


;; a false law of the same shape: a process may decide v1
(invariant decides-v0 {system (fn [s] (every? #{"v0" "None"} (vals (:decision s))))})
