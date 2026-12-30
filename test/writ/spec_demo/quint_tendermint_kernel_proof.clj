(ns writ.spec-demo.quint-tendermint-kernel-proof
  "Tendermint written in Lean by hand (`TM.StepRel`, after quint's Tendermint.qnt and the TLA+
  original it departs from), and induction over it with rounds unbounded: Agreement and
  Validity at n4_f1, Accountability at n4_f2 with the evidence kept and every subset draw,
  each for the TLA+ evidence updates (tlaEvidence = true) and the .qnt's (false).  Also runs
  in it that break Agreement at n4_f2, and what the .qnt's OnQuorumOfNilPrevotes and
  OnRoundCatchup do to the evidence.

  The theorems are about `TM.StepRel`, checked by Lean's kernel on its standard axioms.  That
  `TM.StepRel` says what the .qnt says is a reading, action by action, not a theorem, and
  neither is its agreement with the Clojure model writ.spec-demo.quint-tendermint:
  writ.quint-tendermint-induction-test only replays the runs refuted here in that model.
  Four processes, their values and the proposers of rounds 0-4 are fixed (p1 proposes in any
  later round, which the .qnt does not have); rounds have no MaxRound."
  (:require [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]))

;; ── Core Tendermint types, quorums, state and transitions ─────────────────────────────────

(def ^:private base-forms
  '[;; Four processes, values (v0/v1 valid, v2 invalid, nilVal None), steps, optional round
    (a/inductive TM.Proc [] :in Type (p1) (p2) (p3) (p4))
    (a/inductive TM.Val [] :in Type (v0) (v1) (v2) (nilVal))
    (a/inductive TM.Step [] :in Type (propose) (prevote) (precommit) (decided))
    (a/inductive TM.ROpt [] :in Type (none) (some [r Nat]))

    (a/defn TM.absurd [P :- Prop, h :- False] P (False.elim h))

    (a/defn TM.Valid [v :- TM.Val] Prop
      (Or (= TM.Val v TM.Val.v0) (= TM.Val v TM.Val.v1)))

    ;; 2t+1 = 3 out of 4 processes
    (a/defn TM.HasQuorum [P :- (=> TM.Proc Prop)] Prop
      (Or (And (P TM.Proc.p1) (And (P TM.Proc.p2) (P TM.Proc.p3)))
          (Or (And (P TM.Proc.p1) (And (P TM.Proc.p2) (P TM.Proc.p4)))
              (Or (And (P TM.Proc.p1) (And (P TM.Proc.p3) (P TM.Proc.p4)))
                  (And (P TM.Proc.p2) (And (P TM.Proc.p3) (P TM.Proc.p4)))))))

    ;; t+1 = 2 out of 4 processes (OnRoundCatchup's threshold1)
    (a/defn TM.HasThreshold1 [P :- (=> TM.Proc Prop)] Prop
      (Or (And (P TM.Proc.p1) (P TM.Proc.p2))
          (Or (And (P TM.Proc.p1) (P TM.Proc.p3))
              (Or (And (P TM.Proc.p1) (P TM.Proc.p4))
                  (Or (And (P TM.Proc.p2) (P TM.Proc.p3))
                      (Or (And (P TM.Proc.p2) (P TM.Proc.p4))
                          (And (P TM.Proc.p3) (P TM.Proc.p4))))))))

    (a/defn TM.Polka [msgs :- (=> Nat TM.Proc TM.Val Prop), r :- Nat, v :- TM.Val] Prop
      (TM.HasQuorum (fn [q :- TM.Proc] (msgs r q v))))

    (a/structure TM.Inst []
      (corr (=> TM.Proc Prop))
      (tlaEvidence Bool)
      (proposer (=> Nat TM.Proc)))

    (a/defn TM.n4f1Corr [p :- TM.Proc] Prop
      (Or (= TM.Proc p TM.Proc.p1) (Or (= TM.Proc p TM.Proc.p2) (= TM.Proc p TM.Proc.p3))))

    (a/defn TM.n4f2Corr [p :- TM.Proc] Prop
      (Or (= TM.Proc p TM.Proc.p1) (= TM.Proc p TM.Proc.p2)))

    (a/defn TM.stdProposer [r :- Nat] TM.Proc
      (match r
        0 TM.Proc.p1
        1 TM.Proc.p2
        2 TM.Proc.p3
        3 TM.Proc.p4
        _ TM.Proc.p1))

    (a/defn TM.n4f1 [] TM.Inst (TM.Inst.mk TM.n4f1Corr Bool.true TM.stdProposer))
    (a/defn TM.n4f2Tla [] TM.Inst (TM.Inst.mk TM.n4f2Corr Bool.true TM.stdProposer))
    (a/defn TM.n4f2QntBug [] TM.Inst (TM.Inst.mk TM.n4f2Corr Bool.false TM.stdProposer))
    (a/defn TM.n4f1QntBug [] TM.Inst (TM.Inst.mk TM.n4f1Corr Bool.false TM.stdProposer))

    ;; Full unprojected Tendermint state (evidence kept in full, unbounded Nat rounds)
    (a/structure TM.State []
      (round (=> TM.Proc Nat))
      (step (=> TM.Proc TM.Step))
      (decision (=> TM.Proc TM.Val))
      (lockedVal (=> TM.Proc TM.Val))
      (lockedRound (=> TM.Proc TM.ROpt))
      (validVal (=> TM.Proc TM.Val))
      (validRound (=> TM.Proc TM.ROpt))
      (msgsPropose (=> Nat TM.Proc TM.Val TM.ROpt Prop))
      (msgsPrevote (=> Nat TM.Proc TM.Val Prop))
      (msgsPrecommit (=> Nat TM.Proc TM.Val Prop))
      (evPropose (=> Nat TM.Proc TM.Val TM.ROpt Prop))
      (evPrevote (=> Nat TM.Proc TM.Val Prop))
      (evPrecommit (=> Nat TM.Proc TM.Val Prop)))

    ;; Initial states: every correct process starts at round 0, step propose, no decision/lock/valid,
    ;; no proposals/prevotes/precommits; faulty processes may draw arbitrary non-nil messages;
    ;; all evidence sets are empty. As init-state in quint_tendermint.clj.
    (a/defn TM.Init [inst :- TM.Inst, s :- TM.State] Prop
      (And (forall [p :- TM.Proc]
             (=> (TM.Inst.corr inst p)
                 (And (= Nat (TM.State.round s p) 0)
                      (And (= TM.Step (TM.State.step s p) TM.Step.propose)
                           (And (= TM.Val (TM.State.decision s p) TM.Val.nilVal)
                                (And (= TM.Val (TM.State.lockedVal s p) TM.Val.nilVal)
                                     (And (= TM.ROpt (TM.State.lockedRound s p) TM.ROpt.none)
                                          (And (= TM.Val (TM.State.validVal s p) TM.Val.nilVal)
                                               (And (= TM.ROpt (TM.State.validRound s p) TM.ROpt.none)
                                                    (And (forall [r :- Nat, v :- TM.Val, vr :- TM.ROpt] (Not (TM.State.msgsPropose s r p v vr)))
                                                         (And (forall [r :- Nat, v :- TM.Val] (Not (TM.State.msgsPrevote s r p v)))
                                                              (forall [r :- Nat, v :- TM.Val] (Not (TM.State.msgsPrecommit s r p v))))))))))))))
           (And (And (forall [r :- Nat, p :- TM.Proc, vr :- TM.ROpt] (Not (TM.State.msgsPropose s r p TM.Val.nilVal vr)))
                     (And (forall [r :- Nat, p :- TM.Proc] (Not (TM.State.msgsPrevote s r p TM.Val.nilVal)))
                          (forall [r :- Nat, p :- TM.Proc] (Not (TM.State.msgsPrecommit s r p TM.Val.nilVal)))))
                (And (forall [r :- Nat, p :- TM.Proc, v :- TM.Val, vr :- TM.ROpt] (Not (TM.State.evPropose s r p v vr)))
                     (And (forall [r :- Nat, p :- TM.Proc, v :- TM.Val] (Not (TM.State.evPrevote s r p v)))
                          (forall [r :- Nat, p :- TM.Proc, v :- TM.Val] (Not (TM.State.evPrecommit s r p v))))))))

    ;; Helper: proposal value chosen by InsertProposal (validVal if non-nil, else drawn v)
    (a/defn TM.proposalVal [vv :- TM.Val, v :- TM.Val] TM.Val
      (match vv TM.Val.nilVal v _ vv))

    ;; Helper: lockedRound p <= vr (none is -1 <= vr; some lr requires lr <= vr)
    (a/defn TM.ROptLe [ro :- TM.ROpt, vr :- Nat] Prop
      (forall [lr :- Nat] (=> (= TM.ROpt ro (TM.ROpt.some lr)) (<= lr vr))))

    ;; Exact prevote-value conditions for UponProposalInPropose / UponProposalInProposeAndPrevote
    (a/defn TM.CanPrevotePropose [s :- TM.State, p :- TM.Proc, v :- TM.Val] Prop
      (And (TM.Valid v)
           (Or (= TM.ROpt (TM.State.lockedRound s p) TM.ROpt.none)
               (= TM.Val (TM.State.lockedVal s p) v))))

    (a/defn TM.CanPrevoteVR [s :- TM.State, p :- TM.Proc, v :- TM.Val, vr :- Nat] Prop
      (And (TM.Valid v)
           (Or (TM.ROptLe (TM.State.lockedRound s p) vr)
               (= TM.Val (TM.State.lockedVal s p) v))))

    ;; All 10 Tendermint actions (with UponProposalInPrevoteOrCommitAndPrevote split into its
    ;; prevote-branch and precommit-branch constructors, its guards, broadcasts,
    ;; unchanged fields, and arbitrary subset draws for evidence), after next-states in quint_tendermint.clj.
    (a/inductive TM.StepRel [inst TM.Inst] :in Prop :indices [s TM.State s' TM.State]
      ;; 1. InsertProposal
      (insertProposal [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val]
        [hc (TM.Inst.corr inst p)]
        [hv (TM.Valid v)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hp (= TM.Proc (TM.Inst.proposer inst (TM.State.round s p)) p)]
        [hnoDup (forall [w :- TM.Val, vr :- TM.ROpt] (Not (TM.State.msgsPropose s (TM.State.round s p) p w vr)))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstep (= (=> TM.Proc TM.Step) (TM.State.step s') (TM.State.step s))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                (Iff (TM.State.msgsPropose s' r q w vr)
                     (Or (TM.State.msgsPropose s r q w vr)
                         (And (= Nat r (TM.State.round s p))
                              (And (= TM.Proc q p)
                                   (And (= TM.Val w (TM.proposalVal (TM.State.validVal s p) v))
                                        (= TM.ROpt vr (TM.State.validRound s p))))))))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.evPropose s') (TM.State.evPropose s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 2. UponProposalInPropose
      (uponProposalInPropose [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [mid TM.Val]
        [hc (TM.Inst.corr inst p)]
        [hv (Not (= TM.Val v TM.Val.nilVal))]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hprop (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v TM.ROpt.none)]
        [hmid (Or (And (TM.CanPrevotePropose s p v) (= TM.Val mid v))
                  (And (Not (TM.CanPrevotePropose s p v)) (= TM.Val mid TM.Val.nilVal)))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.prevote)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (Iff (TM.State.msgsPrevote s' r q w)
                    (Or (TM.State.msgsPrevote s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w mid))))))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (Iff (TM.State.evPropose s' r q w vr)
                      (Or (TM.State.evPropose s r q w vr)
                          (And (= Nat r (TM.State.round s p))
                               (And (= TM.Proc q (TM.Inst.proposer inst (TM.State.round s p)))
                                    (And (= TM.Val w v) (= TM.ROpt vr TM.ROpt.none)))))))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 3. UponProposalInProposeAndPrevote
      (uponProposalInProposeAndPrevote [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [vr Nat] [mid TM.Val]
        [hc (TM.Inst.corr inst p)]
        [hv (Not (= TM.Val v TM.Val.nilVal))]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hvr (< vr (TM.State.round s p))]
        [hprop (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v (TM.ROpt.some vr))]
        [hpolka (TM.Polka (TM.State.msgsPrevote s) vr v)]
        [hmid (Or (And (TM.CanPrevoteVR s p v vr) (= TM.Val mid v))
                  (And (Not (TM.CanPrevoteVR s p v vr)) (= TM.Val mid TM.Val.nilVal)))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.prevote)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvrF (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (Iff (TM.State.msgsPrevote s' r q w)
                    (Or (TM.State.msgsPrevote s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w mid))))))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (Iff (TM.State.evPropose s' r q w vr0)
                      (Or (TM.State.evPropose s r q w vr0)
                          (And (= Nat r (TM.State.round s p))
                               (And (= TM.Proc q (TM.Inst.proposer inst (TM.State.round s p)))
                                    (And (= TM.Val w v) (= TM.ROpt vr0 (TM.ROpt.some vr))))))))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (TM.State.evPrevote s r q w)
                         (And (= Nat r vr) (And (= TM.Val w v) (TM.State.msgsPrevote s vr q v))))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 4. UponQuorumOfPrevotesAny (arbitrary subset ev <= msgsPrevote[round p])
      (uponQuorumOfPrevotesAny [s TM.State] [s' TM.State] [p TM.Proc] [ev (=> TM.Proc TM.Val Prop)]
        [hc (TM.Inst.corr inst p)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.prevote)]
        [hevSub (forall [q :- TM.Proc, w :- TM.Val] (=> (ev q w) (TM.State.msgsPrevote s (TM.State.round s p) q w)))]
        [hq (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (ev q w)))))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.precommit)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (Iff (TM.State.msgsPrecommit s' r q w)
                    (Or (TM.State.msgsPrecommit s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal))))))]
        [hevpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.evPropose s') (TM.State.evPropose s))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (TM.State.evPrevote s r q w) (And (= Nat r (TM.State.round s p)) (ev q w)))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 5a. UponProposalInPrevoteOrCommitAndPrevote (step = prevote: locks, updates validVal/validRound, precommits v)
      (uponProposalInPrevoteLock [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [vr TM.ROpt]
        [hc (TM.Inst.corr inst p)]
        [hv (TM.Valid v)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.prevote)]
        [hprop (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v vr)]
        [hpolka (TM.Polka (TM.State.msgsPrevote s) (TM.State.round s p) v)]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.precommit)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlvP (= TM.Val (TM.State.lockedVal s' p) v)]
        [hlvO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Val (TM.State.lockedVal s' q) (TM.State.lockedVal s q))))]
        [hlrP (= TM.ROpt (TM.State.lockedRound s' p) (TM.ROpt.some (TM.State.round s p)))]
        [hlrO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.ROpt (TM.State.lockedRound s' q) (TM.State.lockedRound s q))))]
        [hvvP (= TM.Val (TM.State.validVal s' p) v)]
        [hvvO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Val (TM.State.validVal s' q) (TM.State.validVal s q))))]
        [hvrP (= TM.ROpt (TM.State.validRound s' p) (TM.ROpt.some (TM.State.round s p)))]
        [hvrO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.ROpt (TM.State.validRound s' q) (TM.State.validRound s q))))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (Iff (TM.State.msgsPrecommit s' r q w)
                    (Or (TM.State.msgsPrecommit s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w v))))))]
        [hevpr (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (Iff (TM.State.evPropose s' r q w vr0)
                      (Or (TM.State.evPropose s r q w vr0)
                          (And (= Nat r (TM.State.round s p))
                               (And (= TM.Proc q (TM.Inst.proposer inst (TM.State.round s p)))
                                    (And (= TM.Val w v) (= TM.ROpt vr0 vr)))))))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (TM.State.evPrevote s r q w)
                         (And (= Nat r (TM.State.round s p)) (And (= TM.Val w v) (TM.State.msgsPrevote s (TM.State.round s p) q v))))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 5b. UponProposalInPrevoteOrCommitAndPrevote (step = precommit: validVal/validRound/evPropose/evPrevote)
      (uponProposalInCommitValid [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [vr TM.ROpt]
        [hc (TM.Inst.corr inst p)]
        [hv (TM.Valid v)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.precommit)]
        [hprop (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v vr)]
        [hpolka (TM.Polka (TM.State.msgsPrevote s) (TM.State.round s p) v)]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstep (= (=> TM.Proc TM.Step) (TM.State.step s') (TM.State.step s))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvvP (= TM.Val (TM.State.validVal s' p) v)]
        [hvvO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Val (TM.State.validVal s' q) (TM.State.validVal s q))))]
        [hvrP (= TM.ROpt (TM.State.validRound s' p) (TM.ROpt.some (TM.State.round s p)))]
        [hvrO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.ROpt (TM.State.validRound s' q) (TM.State.validRound s q))))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (Iff (TM.State.evPropose s' r q w vr0)
                      (Or (TM.State.evPropose s r q w vr0)
                          (And (= Nat r (TM.State.round s p))
                               (And (= TM.Proc q (TM.Inst.proposer inst (TM.State.round s p)))
                                    (And (= TM.Val w v) (= TM.ROpt vr0 vr)))))))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (TM.State.evPrevote s r q w)
                         (And (= Nat r (TM.State.round s p)) (And (= TM.Val w v) (TM.State.msgsPrevote s (TM.State.round s p) q v))))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 6. UponQuorumOfPrecommitsAny (arbitrary subset ev <= msgsPrecommit[round p])
      (uponQuorumOfPrecommitsAny [s TM.State] [s' TM.State] [p TM.Proc] [ev (=> TM.Proc TM.Val Prop)]
        [hc (TM.Inst.corr inst p)]
        [hnd (Not (= TM.Step (TM.State.step s p) TM.Step.decided))]
        [hevSub (forall [q :- TM.Proc, w :- TM.Val] (=> (ev q w) (TM.State.msgsPrecommit s (TM.State.round s p) q w)))]
        [hq (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (ev q w)))))]
        [hroundP (= Nat (TM.State.round s' p) (+ (TM.State.round s p) 1))]
        [hroundO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= Nat (TM.State.round s' q) (TM.State.round s q))))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.propose)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.evPropose s') (TM.State.evPropose s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrecommit s' r q w)
                     (Or (TM.State.evPrecommit s r q w) (And (= Nat r (TM.State.round s p)) (ev q w)))))]
        :where [s s'])
      ;; 7. UponProposalInPrecommitNoDecision
      (uponProposalInPrecommitNoDecision [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [r Nat] [vr TM.ROpt]
        [hc (TM.Inst.corr inst p)]
        [hv (TM.Valid v)]
        [hnd (= TM.Val (TM.State.decision s p) TM.Val.nilVal)]
        [hprop (TM.State.msgsPropose s r (TM.Inst.proposer inst r) v vr)]
        [hquorum (TM.Polka (TM.State.msgsPrecommit s) r v)]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.decided)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdecP (= TM.Val (TM.State.decision s' p) v)]
        [hdecO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Val (TM.State.decision s' q) (TM.State.decision s q))))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (forall [r0 :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (Iff (TM.State.evPropose s' r0 q w vr0)
                      (Or (TM.State.evPropose s r0 q w vr0)
                          (And (= Nat r0 r)
                               (And (= TM.Proc q (TM.Inst.proposer inst r))
                                    (And (= TM.Val w v) (= TM.ROpt vr0 vr)))))))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (forall [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrecommit s' r0 q w)
                     (Or (TM.State.evPrecommit s r0 q w)
                         (And (= Nat r0 r) (And (= TM.Val w v) (TM.State.msgsPrecommit s r q v))))))]
        :where [s s'])
      ;; 8. OnTimeoutPropose
      (onTimeoutPropose [s TM.State] [s' TM.State] [p TM.Proc]
        [hc (TM.Inst.corr inst p)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hnp (Not (= TM.Proc p (TM.Inst.proposer inst (TM.State.round s p))))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.prevote)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (Iff (TM.State.msgsPrevote s' r q w)
                    (Or (TM.State.msgsPrevote s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal))))))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.evPropose s') (TM.State.evPropose s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 9. OnQuorumOfNilPrevotes (TLA+ vs .qnt evidence update selected by inst.tlaEvidence)
      (onQuorumOfNilPrevotes [s TM.State] [s' TM.State] [p TM.Proc]
        [hc (TM.Inst.corr inst p)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.prevote)]
        [hpolka (TM.Polka (TM.State.msgsPrevote s) (TM.State.round s p) TM.Val.nilVal)]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.precommit)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (Iff (TM.State.msgsPrecommit s' r q w)
                    (Or (TM.State.msgsPrecommit s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal))))))]
        [hevpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.evPropose s') (TM.State.evPropose s))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal)))
                         (match (TM.Inst.tlaEvidence inst)
                           Bool.true (TM.State.evPrevote s r q w)
                           Bool.false (TM.State.evPrecommit s r q w)))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 10. OnRoundCatchup (arbitrary subsets evPr <= msgsPropose[r'], evPv <= msgsPrevote[r'], evPc <= msgsPrecommit[r'])
      (onRoundCatchup [s TM.State] [s' TM.State] [p TM.Proc] [r' Nat]
        [evPr (=> TM.Proc TM.Val TM.ROpt Prop)]
        [evPv (=> TM.Proc TM.Val Prop)]
        [evPc (=> TM.Proc TM.Val Prop)]
        [hc (TM.Inst.corr inst p)]
        [hnd (Not (= TM.Step (TM.State.step s p) TM.Step.decided))]
        [hgt (< (TM.State.round s p) r')]
        [hevPrSub (forall [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt] (=> (evPr q w vr) (TM.State.msgsPropose s r' q w vr)))]
        [hevPvSub (forall [q :- TM.Proc, w :- TM.Val] (=> (evPv q w) (TM.State.msgsPrevote s r' q w)))]
        [hevPcSub (forall [q :- TM.Proc, w :- TM.Val] (=> (evPc q w) (TM.State.msgsPrecommit s r' q w)))]
        [ht1 (TM.HasThreshold1 (fn [q :- TM.Proc]
                                 (Or (Exists (fn [w :- TM.Val] (Exists (fn [vr :- TM.ROpt] (evPr q w vr)))))
                                     (Or (Exists (fn [w :- TM.Val] (evPv q w)))
                                         (Exists (fn [w :- TM.Val] (evPc q w)))))))]
        [hroundP (= Nat (TM.State.round s' p) r')]
        [hroundO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= Nat (TM.State.round s' q) (TM.State.round s q))))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.propose)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hvv (= (=> TM.Proc TM.Val) (TM.State.validVal s') (TM.State.validVal s))]
        [hvr (= (=> TM.Proc TM.ROpt) (TM.State.validRound s') (TM.State.validRound s))]
        [hmpr (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s') (TM.State.msgsPropose s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hevpr (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (Iff (TM.State.evPropose s' r q w vr)
                      (Or (TM.State.evPropose s r q w vr) (And (= Nat r r') (evPr q w vr)))))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (TM.State.evPrevote s r q w) (And (= Nat r r') (evPv q w)))))]
        [hepc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrecommit s' r q w)
                     (Or (TM.State.evPrecommit s r q w)
                         (And (= Nat r r')
                              (match (TM.Inst.tlaEvidence inst)
                                Bool.true (evPc q w)
                                Bool.false (evPv q w))))))]
        :where [s s']))

    ;; RTS packaging for Writ.RTS
    (a/defn TM.rts [inst :- TM.Inst] (Writ.RTS Unit TM.State Unit)
      (Writ.RTS.mk (fn [_ :- Unit] True)
                   (fn [_ :- Unit, s :- TM.State] (TM.Init inst s))
                   (fn [_ :- Unit, s :- TM.State, _ :- Unit, s' :- TM.State] (TM.StepRel inst s s'))))

    ;; Properties: Agreement, Validity, Equivocation, Amnesia, Accountability
    (a/defn TM.Agreement [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc, q :- TM.Proc]
        (=> (TM.Inst.corr inst p) (TM.Inst.corr inst q)
            (Not (= TM.Val (TM.State.decision s p) TM.Val.nilVal))
            (Not (= TM.Val (TM.State.decision s q) TM.Val.nilVal))
            (= TM.Val (TM.State.decision s p) (TM.State.decision s q)))))

    (a/defn TM.Validity [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p)
            (Or (= TM.Val (TM.State.decision s p) TM.Val.nilVal)
                (TM.Valid (TM.State.decision s p))))))

    (a/defn TM.EquivocationBy [s :- TM.State, p :- TM.Proc] Prop
      (Or (Exists (fn [r :- Nat] (Exists (fn [v1 :- TM.Val] (Exists (fn [vr1 :- TM.ROpt]
            (Exists (fn [v2 :- TM.Val] (Exists (fn [vr2 :- TM.ROpt]
              (And (Or (Not (= TM.Val v1 v2)) (Not (= TM.ROpt vr1 vr2)))
                   (And (TM.State.evPropose s r p v1 vr1) (TM.State.evPropose s r p v2 vr2)))))))))))))
          (Or (Exists (fn [r :- Nat] (Exists (fn [v1 :- TM.Val] (Exists (fn [v2 :- TM.Val]
                (And (Not (= TM.Val v1 v2)) (And (TM.State.evPrevote s r p v1) (TM.State.evPrevote s r p v2)))))))))
              (Exists (fn [r :- Nat] (Exists (fn [v1 :- TM.Val] (Exists (fn [v2 :- TM.Val]
                (And (Not (= TM.Val v1 v2)) (And (TM.State.evPrecommit s r p v1) (TM.State.evPrecommit s r p v2))))))))))))

    (a/defn TM.AmnesiaBy [s :- TM.State, p :- TM.Proc] Prop
      (Exists (fn [r1 :- Nat] (Exists (fn [r2 :- Nat] (Exists (fn [v1 :- TM.Val] (Exists (fn [v2 :- TM.Val]
        (And (< r1 r2)
             (And (TM.Valid v1)
                  (And (TM.Valid v2)
                       (And (Not (= TM.Val v1 v2))
                            (And (TM.State.evPrecommit s r1 p v1)
                                 (And (TM.State.evPrevote s r2 p v2)
                                      (forall [r :- Nat] (=> (<= r1 r) (< r r2) (Not (TM.Polka (TM.State.evPrevote s) r v2)))))))))))))))))))

    ;; n4_f2 Accountability: either Agreement holds, or both faulty processes (p3, p4: >= t+1 = 2)
    ;; have equivocation or amnesia evidence in the state's evidence sets.
    (a/defn TM.AccountabilityN4F2 [s :- TM.State] Prop
      (Or (TM.Agreement TM.n4f2Tla s)
          (And (Or (TM.EquivocationBy s TM.Proc.p3) (TM.AmnesiaBy s TM.Proc.p3))
               (Or (TM.EquivocationBy s TM.Proc.p4) (TM.AmnesiaBy s TM.Proc.p4)))))])

;; ── Inductive invariant TypedInv (TLA+ TendermintAccInv_004_draft.tla + lock history) ──

(def ^:private inv-forms
  '[(a/defn TM.NoFuture [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p)
            (And (forall [r :- Nat, v :- TM.Val]
                   (=> (< (TM.State.round s p) r)
                       (And (Not (TM.State.msgsPrevote s r p v)) (Not (TM.State.msgsPrecommit s r p v)))))
                 (And (forall [v :- TM.Val]
                        (=> (= TM.Step (TM.State.step s p) TM.Step.propose)
                            (And (Not (TM.State.msgsPrevote s (TM.State.round s p) p v))
                                 (Not (TM.State.msgsPrecommit s (TM.State.round s p) p v)))))
                      (forall [v :- TM.Val]
                        (=> (= TM.Step (TM.State.step s p) TM.Step.prevote)
                            (Not (TM.State.msgsPrecommit s (TM.State.round s p) p v)))))))))

    (a/defn TM.NoCorrEquiv [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p)
            (And (forall [r :- Nat, v1 :- TM.Val, v2 :- TM.Val]
                   (=> (TM.State.msgsPrevote s r p v1) (TM.State.msgsPrevote s r p v2) (= TM.Val v1 v2)))
                 (forall [r :- Nat, v1 :- TM.Val, v2 :- TM.Val]
                   (=> (TM.State.msgsPrecommit s r p v1) (TM.State.msgsPrecommit s r p v2) (= TM.Val v1 v2)))))))

    (a/defn TM.LockInv [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p)
            (And (=> (= TM.ROpt (TM.State.lockedRound s p) TM.ROpt.none)
                     (= TM.Val (TM.State.lockedVal s p) TM.Val.nilVal))
                 (And (forall [lr :- Nat]
                        (=> (= TM.ROpt (TM.State.lockedRound s p) (TM.ROpt.some lr))
                            (And (<= lr (TM.State.round s p))
                                 (And (=> (Or (= TM.Step (TM.State.step s p) TM.Step.propose)
                                              (= TM.Step (TM.State.step s p) TM.Step.prevote))
                                          (< lr (TM.State.round s p)))
                                      (And (TM.Valid (TM.State.lockedVal s p))
                                           (TM.Polka (TM.State.evPrevote s) lr (TM.State.lockedVal s p)))))))
                      (forall [r1 :- Nat, v1 :- TM.Val]
                        (=> (TM.Valid v1) (TM.State.msgsPrecommit s r1 p v1)
                            (Exists (fn [lr :- Nat]
                              (And (= TM.ROpt (TM.State.lockedRound s p) (TM.ROpt.some lr))
                                   (And (<= r1 lr)
                                        (And (=> (= Nat lr r1) (= TM.Val (TM.State.lockedVal s p) v1))
                                             (TM.Polka (TM.State.evPrevote s) r1 v1)))))))))))))

    (a/defn TM.LockHistory [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p)
            (forall [r1 :- Nat, r2 :- Nat, v1 :- TM.Val, v2 :- TM.Val]
              (=> (TM.Valid v1) (TM.Valid v2) (Not (= TM.Val v1 v2)) (< r1 r2)
                  (TM.State.msgsPrecommit s r1 p v1) (TM.State.msgsPrevote s r2 p v2)
                  (Exists (fn [r :- Nat] (And (<= r1 r) (And (< r r2) (TM.Polka (TM.State.evPrevote s) r v2))))))))))

    (a/defn TM.DecisionInv [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p) (Not (= TM.Val (TM.State.decision s p) TM.Val.nilVal))
            (And (TM.Valid (TM.State.decision s p))
                 (Exists (fn [r :- Nat] (TM.Polka (TM.State.evPrecommit s) r (TM.State.decision s p))))))))

    (a/defn TM.EvSubMsgs [s :- TM.State] Prop
      (And (forall [r :- Nat, p :- TM.Proc, v :- TM.Val]
             (=> (TM.State.evPrevote s r p v) (TM.State.msgsPrevote s r p v)))
           (forall [r :- Nat, p :- TM.Proc, v :- TM.Val]
             (=> (TM.State.evPrecommit s r p v) (TM.State.msgsPrecommit s r p v)))))

    (a/defn TM.TypedInv [inst :- TM.Inst, s :- TM.State] Prop
      (And (TM.NoFuture inst s)
           (And (TM.NoCorrEquiv inst s)
                (And (TM.LockInv inst s)
                     (And (TM.LockHistory inst s)
                          (And (TM.DecisionInv inst s) (TM.EvSubMsgs s)))))))

    ;; Faulty processes never emit nilVal prevotes: Init forbids all nilVal prevotes, and
    ;; every StepRel transition that adds a prevote adds it for a correct process p.
    (a/defn TM.NoFaultyNilPrevote [inst :- TM.Inst, s :- TM.State] Prop
      (forall [r :- Nat, q :- TM.Proc]
        (=> (TM.State.msgsPrevote s r q TM.Val.nilVal) (TM.Inst.corr inst q))))

    ;; No round ever forms a nil-prevote quorum (dead guard for OnQuorumOfNilPrevotes at n4_f2).
    (a/defn TM.NoNilQuorum [s :- TM.State] Prop
      (forall [r :- Nat] (Not (TM.Polka (TM.State.msgsPrevote s) r TM.Val.nilVal))))

    (a/defn TM.EvPrevoteSubMsgs [s :- TM.State] Prop
      (forall [r :- Nat, p :- TM.Proc, v :- TM.Val]
        (=> (TM.State.evPrevote s r p v) (TM.State.msgsPrevote s r p v))))

    (a/defn TM.EvPrecommitSubMsgs [s :- TM.State] Prop
      (forall [r :- Nat, p :- TM.Proc, v :- TM.Val]
        (=> (TM.State.evPrecommit s r p v) (TM.State.msgsPrecommit s r p v))))

    ;; Genuine precommit evidence: precommits present in BOTH msgsPrecommit and evPrecommit.
    ;; Monotonic even under .qnt OnRoundCatchup (which unions evPrevote into evPrecommit).
    (a/defn TM.RealEvPrecommit [s :- TM.State, r :- Nat, p :- TM.Proc, v :- TM.Val] Prop
      (And (TM.State.msgsPrecommit s r p v) (TM.State.evPrecommit s r p v)))

    (a/defn TM.DecisionInvReal [inst :- TM.Inst, s :- TM.State] Prop
      (forall [p :- TM.Proc]
        (=> (TM.Inst.corr inst p) (Not (= TM.Val (TM.State.decision s p) TM.Val.nilVal))
            (And (TM.Valid (TM.State.decision s p))
                 (Exists (fn [r :- Nat] (TM.Polka (TM.RealEvPrecommit s) r (TM.State.decision s p))))))))

    ;; Relaxed inductive invariant that holds for both TLA+ instances and .qnt n4_f2:
    ;; drops evPrecommit <= msgsPrecommit (violated by .qnt OnRoundCatchup), records
    ;; RealEvPrecommit quorums on decisions, keeps evPrevote <= msgsPrevote, and tracks
    ;; NoFaultyNilPrevote (making OnQuorumOfNilPrevotes unreachable at n4_f2).
    (a/defn TM.QntInv [inst :- TM.Inst, s :- TM.State] Prop
      (And (TM.NoFuture inst s)
           (And (TM.NoCorrEquiv inst s)
                (And (TM.LockInv inst s)
                     (And (TM.LockHistory inst s)
                          (And (TM.DecisionInvReal inst s)
                               (And (TM.EvPrevoteSubMsgs s)
                                    (TM.NoFaultyNilPrevote inst s))))))))])

;; ── Reusable helper lemmas (quorum intersection, monotonicity, minimal polka) ───────────

(def ^:private lemma-forms
  '[;; Monotonicity of HasQuorum and Polka
    (a/theorem TM.quorum_mono
      [P :- (=> TM.Proc Prop), Q :- (=> TM.Proc Prop),
       hPQ :- (forall [p :- TM.Proc] (=> (P p) (Q p))),
       hP :- (TM.HasQuorum P)]
      (TM.HasQuorum Q)
      (unfold TM.HasQuorum at hP)
      (unfold TM.HasQuorum)
      (rcases hP with (or [hp1 [hp2 hp3]] (or [hp1 [hp2 hp4]] (or [hp1 [hp3 hp4]] [hp2 [hp3 hp4]]))))
      (exact (Or.inl (And.intro (hPQ TM.Proc.p1 hp1) (And.intro (hPQ TM.Proc.p2 hp2) (hPQ TM.Proc.p3 hp3)))))
      (exact (Or.inr (Or.inl (And.intro (hPQ TM.Proc.p1 hp1) (And.intro (hPQ TM.Proc.p2 hp2) (hPQ TM.Proc.p4 hp4))))))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (hPQ TM.Proc.p1 hp1) (And.intro (hPQ TM.Proc.p3 hp3) (hPQ TM.Proc.p4 hp4)))))))
      (exact (Or.inr (Or.inr (Or.inr (And.intro (hPQ TM.Proc.p2 hp2) (And.intro (hPQ TM.Proc.p3 hp3) (hPQ TM.Proc.p4 hp4))))))))

    (a/theorem TM.polka_mono
      [m1 :- (=> Nat TM.Proc TM.Val Prop), m2 :- (=> Nat TM.Proc TM.Val Prop),
       r :- Nat, v :- TM.Val,
       hsub :- (forall [q :- TM.Proc] (=> (m1 r q v) (m2 r q v))),
       hp :- (TM.Polka m1 r v)]
      (TM.Polka m2 r v)
      (exact (TM.quorum_mono (fn [q :- TM.Proc] (m1 r q v)) (fn [q :- TM.Proc] (m2 r q v)) hsub hp)))

    ;; Every quorum of 3 out of 4 has a correct process in n4_f2 (hence also in n4_f1)
    (a/theorem TM.quorum_has_n4f2_corr
      [P :- (=> TM.Proc Prop), hP :- (TM.HasQuorum P)]
      (Exists (fn [c :- TM.Proc] (And (TM.n4f2Corr c) (P c))))
      (unfold TM.HasQuorum at hP)
      (rcases hP with (or [hp1 [hp2 hp3]] (or [hp1 [hp2 hp4]] (or [hp1 [hp3 hp4]] [hp2 [hp3 hp4]]))))
      (refine' (Exists.intro TM.Proc.p1 _)) (exact (And.intro (Or.inl (Eq.refl TM.Proc.p1)) hp1))
      (refine' (Exists.intro TM.Proc.p1 _)) (exact (And.intro (Or.inl (Eq.refl TM.Proc.p1)) hp1))
      (refine' (Exists.intro TM.Proc.p1 _)) (exact (And.intro (Or.inl (Eq.refl TM.Proc.p1)) hp1))
      (refine' (Exists.intro TM.Proc.p2 _)) (exact (And.intro (Or.inr (Eq.refl TM.Proc.p2)) hp2)))

    (a/theorem TM.quorum_has_n4f1_corr
      [P :- (=> TM.Proc Prop), hP :- (TM.HasQuorum P)]
      (Exists (fn [c :- TM.Proc] (And (TM.n4f1Corr c) (P c))))
      (obtain [c hc] := (TM.quorum_has_n4f2_corr P hP))
      (rcases hc with [hcorr hp])
      (rcases hcorr with (or h1 h2))
      (refine' (Exists.intro c _)) (exact (And.intro (Or.inl h1) hp))
      (refine' (Exists.intro c _)) (exact (And.intro (Or.inr (Or.inl h2)) hp)))

    ;; n4_f1 quorum intersection: any two quorums share a correct process in {p1, p2, p3}
    (a/theorem TM.quorum_inter_n4f1
      [P :- (=> TM.Proc Prop), Q :- (=> TM.Proc Prop),
       hP :- (TM.HasQuorum P), hQ :- (TM.HasQuorum Q)]
      (Exists (fn [c :- TM.Proc] (And (TM.n4f1Corr c) (And (P c) (Q c)))))
      (by_cases hp1 :- (And (P TM.Proc.p1) (Q TM.Proc.p1)))
      (refine' (Exists.intro TM.Proc.p1 _)) (exact (And.intro (Or.inl (Eq.refl TM.Proc.p1)) hp1))
      (by_cases hp2 :- (And (P TM.Proc.p2) (Q TM.Proc.p2)))
      (refine' (Exists.intro TM.Proc.p2 _)) (exact (And.intro (Or.inr (Or.inl (Eq.refl TM.Proc.p2))) hp2))
      (by_cases hp3 :- (And (P TM.Proc.p3) (Q TM.Proc.p3)))
      (refine' (Exists.intro TM.Proc.p3 _)) (exact (And.intro (Or.inr (Or.inr (Eq.refl TM.Proc.p3))) hp3))
      (unfold TM.HasQuorum at hP)
      (unfold TM.HasQuorum at hQ)
      (apply TM.absurd)
      (rcases hP with (or [a1 [a2 a3]] (or [a1 [a2 a4]] (or [a1 [a3 a4]] [a2 [a3 a4]]))))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp2 (And.intro a2 b2)))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp2 (And.intro a2 b2)))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp1 (And.intro a1 b1)))
      (exact (hp3 (And.intro a3 b3)))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (hp2 (And.intro a2 b2)))
      (exact (hp2 (And.intro a2 b2)))
      (exact (hp3 (And.intro a3 b3)))
      (exact (hp2 (And.intro a2 b2))))

    ;; n4_f2 quorum intersection: if neither p1 nor p2 is in P /\ Q, then BOTH p3 and p4 are in P /\ Q
    (a/theorem TM.quorum_inter_n4f2
      [P :- (=> TM.Proc Prop), Q :- (=> TM.Proc Prop),
       hP :- (TM.HasQuorum P), hQ :- (TM.HasQuorum Q),
       hn1 :- (Not (And (P TM.Proc.p1) (Q TM.Proc.p1))),
       hn2 :- (Not (And (P TM.Proc.p2) (Q TM.Proc.p2)))]
      (And (And (P TM.Proc.p3) (Q TM.Proc.p3)) (And (P TM.Proc.p4) (Q TM.Proc.p4)))
      (unfold TM.HasQuorum at hP)
      (unfold TM.HasQuorum at hQ)
      (rcases hP with (or [a1 [a2 a3]] (or [a1 [a2 a4]] (or [a1 [a3 a4]] [a2 [a3 a4]]))))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn2 (And.intro a2 b2))))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn2 (And.intro a2 b2))))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (False.elim (hn1 (And.intro a1 b1))))
      (exact (And.intro (And.intro a3 b3) (And.intro a4 b4)))
      (rcases hQ with (or [b1 [b2 b3]] (or [b1 [b2 b4]] (or [b1 [b3 b4]] [b2 [b3 b4]]))))
      (exact (False.elim (hn2 (And.intro a2 b2))))
      (exact (False.elim (hn2 (And.intro a2 b2))))
      (exact (And.intro (And.intro a3 b3) (And.intro a4 b4)))
      (exact (False.elim (hn2 (And.intro a2 b2)))))

    ;; Strong induction on Nat: least round r* >= r1 satisfying P
    (a/theorem TM.min_nat_from
      [P :- (=> Nat Prop), r1 :- Nat, d :- Nat, h :- (P (+ r1 d))]
      (Exists (fn [r :- Nat] (And (<= r1 r) (And (P r) (forall [k :- Nat] (=> (<= r1 k) (< k r) (Not (P k))))))))
      (have aux (forall [n :- Nat, k :- Nat]
                  (=> (<= k n) (P (+ r1 k))
                      (Exists (fn [r :- Nat] (And (<= r1 r) (And (P r) (forall [j :- Nat] (=> (<= r1 j) (< j r) (Not (P j)))))))))))
      (intro n)
      (induction n)
      (intro k hk hp)
      (have hk0 (= Nat k 0)) (omega)
      (subst hk0)
      (refine' (Exists.intro r1 _))
      (refine' (And.intro _ (And.intro _ _)))
      (omega)
      (exact hp)
      (intro j hj1 hj2) (omega)
      (rename_i n ih)
      (intro k hk hp)
      (by_cases hex :- (Exists (fn [m :- Nat] (And (<= m n) (P (+ r1 m))))))
      (obtain [m hm] := hex)
      (exact (ih m (And.left hm) (And.right hm)))
      (have hkn (= Nat k (+ n 1)))
      (rcases (Classical.em (<= k n)) with (or hle hgt))
      (apply TM.absurd) (apply hex) (refine' (Exists.intro k _)) (exact (And.intro hle hp))
      (omega)
      (subst hkn)
      (refine' (Exists.intro (+ r1 (+ n 1)) _))
      (refine' (And.intro _ (And.intro hp _)))
      (omega)
      (intro j hj1 hj2 hpj)
      (have hsub (= Nat (+ r1 (- j r1)) j)) (omega)
      (have hle (<= (- j r1) n)) (omega)
      (apply hex) (refine' (Exists.intro (- j r1) _))
      (exact (And.intro hle (Eq.mpr (congrArg P hsub) hpj)))
      (exact (aux d d (Nat.le_refl d) h)))

    (a/theorem TM.min_ge
      [P :- (=> Nat Prop), r1 :- Nat, r2 :- Nat, hle :- (<= r1 r2), h :- (P r2)]
      (Exists (fn [r :- Nat] (And (<= r1 r) (And (P r) (forall [k :- Nat] (=> (<= r1 k) (< k r) (Not (P k))))))))
      (have hadd (= Nat (+ r1 (- r2 r1)) r2)) (omega)
      (exact (TM.min_nat_from P r1 (- r2 r1) (Eq.mpr (congrArg P hadd) h))))

    ;; nilVal is not Valid
    (a/theorem TM.not_valid_nilVal [] (Not (TM.Valid TM.Val.nilVal))
      (intro h)
      (rcases h with (or h0 h1))
      (cases h0)
      (cases h1))

    (a/theorem TM.iff_refl [P :- Prop] (Iff P P)
      (exact (Iff.intro (fn [h :- P] h) (fn [h :- P] h))))

    ;; At n4_f2 (corr = {p1, p2}), NoFaultyNilPrevote rules out every nil-prevote quorum
    ;; because every 3-of-4 quorum contains either p3 or p4.
    (a/theorem TM.n4f2_noFaultyNilPrevote_implies_noNilQuorum
      [inst :- TM.Inst, s :- TM.State,
       hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr),
       hinv :- (TM.NoFaultyNilPrevote inst s)]
      (TM.NoNilQuorum s)
      (intro r hpolka)
      (have hnot3 (Not (TM.State.msgsPrevote s r TM.Proc.p3 TM.Val.nilVal)))
      (intro h3) (have hc3 (TM.Inst.corr inst TM.Proc.p3)) (exact (hinv r TM.Proc.p3 h3))
      (rw [hcorr] at hc3) (rcases hc3 with (or c1 c2)) (cases c1) (cases c2)
      (have hnot4 (Not (TM.State.msgsPrevote s r TM.Proc.p4 TM.Val.nilVal)))
      (intro h4) (have hc4 (TM.Inst.corr inst TM.Proc.p4)) (exact (hinv r TM.Proc.p4 h4))
      (rw [hcorr] at hc4) (rcases hc4 with (or c1 c2)) (cases c1) (cases c2)
      (unfold TM.Polka TM.HasQuorum at hpolka)
      (rcases hpolka with (or [_ [_ h3]] (or [_ [_ h4]] (or [_ [h3 _]] [_ [h3 _]]))))
      (exact (hnot3 h3)) (exact (hnot4 h4)) (exact (hnot3 h3)) (exact (hnot3 h3)))])

;; ── Safety consequences of TypedInv (Lock Lemma -> n4_f1 Agreement & n4_f2 Accountability) ─

(def ^:private safety-forms
  '[;; Validity follows directly from DecisionInv
    (a/theorem TM.typedInv_implies_validity
      [inst :- TM.Inst, s :- TM.State, hinv :- (TM.TypedInv inst s)]
      (TM.Validity inst s)
      (rcases hinv with [_ [_ [_ [_ [hdec _]]]]])
      (intro p hc)
      (by_cases hnil :- (= TM.Val (TM.State.decision s p) TM.Val.nilVal))
      (exact (Or.inl hnil))
      (exact (Or.inr (And.left (hdec p hc hnil)))))

    ;; Helper: any evPrecommit quorum of valid v at r implies Polka evPrevote r v
    ;; (requires at least one correct process in the quorum, which holds for n4_f1 and n4_f2)
    (a/theorem TM.ev_precommit_quorum_implies_ev_polka
      [inst :- TM.Inst, s :- TM.State, r :- Nat, v :- TM.Val,
       hinv :- (TM.TypedInv inst s),
       hv :- (TM.Valid v),
       hq :- (TM.Polka (TM.State.evPrecommit s) r v),
       hcorr :- (Exists (fn [c :- TM.Proc] (And (TM.Inst.corr inst c) (TM.State.evPrecommit s r c v))))]
      (TM.Polka (TM.State.evPrevote s) r v)
      (rcases hinv with [_ [_ [hlock [_ [_ hev]]]]])
      (obtain [c hc] := hcorr)
      (have hpc (TM.State.msgsPrecommit s r c v)) (exact (And.right hev r c v (And.right hc)))
      (obtain [lr hlr] := (And.right (And.right (hlock c (And.left hc))) r v hv hpc))
      (exact (And.right (And.right (And.right hlr)))))

    ;; Core n4_f1 Lock Lemma: no two valid values v1 != v2 can both have evPrecommit quorums
    (a/theorem TM.n4f1_no_conflicting_quorums
      [s :- TM.State, r1 :- Nat, r2 :- Nat, v1 :- TM.Val, v2 :- TM.Val,
       hinv :- (TM.TypedInv TM.n4f1 s),
       hv1 :- (TM.Valid v1), hv2 :- (TM.Valid v2), hne :- (Not (= TM.Val v1 v2)),
       hle :- (<= r1 r2),
       hq1 :- (TM.Polka (TM.State.evPrecommit s) r1 v1),
       hq2 :- (TM.Polka (TM.State.evPrecommit s) r2 v2)]
      False
      (have hpolka2 (TM.Polka (TM.State.evPrevote s) r2 v2))
      (exact (TM.ev_precommit_quorum_implies_ev_polka TM.n4f1 s r2 v2 hinv hv2 hq2
               (TM.quorum_has_n4f1_corr (fn [q :- TM.Proc] (TM.State.evPrecommit s r2 q v2)) hq2)))
      (obtain [rstar hrstar] := (TM.min_ge (fn [r :- Nat] (TM.Polka (TM.State.evPrevote s) r v2)) r1 r2 hle hpolka2))
      (rcases hrstar with [hr1le [hpolkastar hmin]])
      (rcases hinv with [_ [heq [hlock [hhist [_ hev]]]]])
      (by_cases hreq :- (= Nat rstar r1))
      ;; Case r* = r1: polka(r1, v1) and polka(r1, v2) share a correct process -> contradicts NoCorrEquiv
      (have hpolka1 (TM.Polka (TM.State.evPrevote s) r1 v1))
      (obtain [c1 hc1] := (TM.quorum_has_n4f1_corr (fn [q :- TM.Proc] (TM.State.evPrecommit s r1 q v1)) hq1))
      (obtain [lr1 hlr1] := (And.right (And.right (hlock c1 (And.left hc1))) r1 v1 hv1 (And.right hev r1 c1 v1 (And.right hc1))))
      (exact (And.right (And.right (And.right hlr1))))
      (have hpolka2_r1 (TM.Polka (TM.State.evPrevote s) r1 v2))
      (exact (Eq.mpr (congrArg (fn [r :- Nat] (TM.Polka (TM.State.evPrevote s) r v2)) (Eq.symm hreq)) hpolkastar))
      (obtain [c hc] := (TM.quorum_inter_n4f1 (fn [q :- TM.Proc] (TM.State.evPrevote s r1 q v1))
                                              (fn [q :- TM.Proc] (TM.State.evPrevote s r1 q v2)) hpolka1 hpolka2_r1))
      (rcases hc with [hcc [hpv1 hpv2]])
      (exact (hne (And.left (heq c hcc) r1 v1 v2 (And.left hev r1 c v1 hpv1) (And.left hev r1 c v2 hpv2))))
      ;; Case r1 < r*: precommit_quorum(r1, v1) and polka(r*, v2) share a correct process -> LockHistory contradicts minimality
      (have hlt (< r1 rstar)) (omega)
      (obtain [c hc] := (TM.quorum_inter_n4f1 (fn [q :- TM.Proc] (TM.State.evPrecommit s r1 q v1))
                                              (fn [q :- TM.Proc] (TM.State.evPrevote s rstar q v2)) hq1 hpolkastar))
      (rcases hc with [hcc [hpc1 hpv2]])
      (obtain [r hr] := (hhist c hcc r1 rstar v1 v2 hv1 hv2 hne hlt
                               (And.right hev r1 c v1 hpc1) (And.left hev rstar c v2 hpv2)))
      (exact (hmin r (And.left hr) (And.left (And.right hr)) (And.right (And.right hr)))))

    ;; n4_f1 TypedInv implies Agreement
    (a/theorem TM.typedInv_implies_n4f1_agreement
      [s :- TM.State, hinv :- (TM.TypedInv TM.n4f1 s)]
      (TM.Agreement TM.n4f1 s)
      (intro p q hp hq hpn hqn)
      (by_cases heq :- (= TM.Val (TM.State.decision s p) (TM.State.decision s q)))
      (exact heq)
      (apply TM.absurd)
      (have hdec (TM.DecisionInv TM.n4f1 s))
      (exact (And.left (And.right (And.right (And.right (And.right hinv))))))
      (have hdp (And (TM.Valid (TM.State.decision s p)) (Exists (fn [r :- Nat] (TM.Polka (TM.State.evPrecommit s) r (TM.State.decision s p))))))
      (exact (hdec p hp hpn))
      (have hdq (And (TM.Valid (TM.State.decision s q)) (Exists (fn [r :- Nat] (TM.Polka (TM.State.evPrecommit s) r (TM.State.decision s q))))))
      (exact (hdec q hq hqn))
      (obtain [r1 hr1] := (And.right hdp))
      (obtain [r2 hr2] := (And.right hdq))
      (rcases (Classical.em (<= r1 r2)) with (or hle hgt))
      (exact (TM.n4f1_no_conflicting_quorums s r1 r2 (TM.State.decision s p) (TM.State.decision s q)
                hinv (And.left hdp) (And.left hdq) heq hle hr1 hr2))
      (have hle2 (<= r2 r1)) (omega)
      (have hne2 (Not (= TM.Val (TM.State.decision s q) (TM.State.decision s p))))
      (intro hsym) (exact (heq (Eq.symm hsym)))
      (exact (TM.n4f1_no_conflicting_quorums s r2 r1 (TM.State.decision s q) (TM.State.decision s p)
                hinv (And.left hdq) (And.left hdp) hne2 hle2 hr2 hr1)))

    ;; Core n4_f2 Accountability Lemma: conflicting evPrecommit quorums at r1 <= r2 imply
    ;; BOTH p3 and p4 have either EquivocationBy or AmnesiaBy evidence in s!
    (a/theorem TM.n4f2_conflicting_quorums_imply_faulty_detected
      [s :- TM.State, r1 :- Nat, r2 :- Nat, v1 :- TM.Val, v2 :- TM.Val,
       hinv :- (TM.TypedInv TM.n4f2Tla s),
       hv1 :- (TM.Valid v1), hv2 :- (TM.Valid v2), hne :- (Not (= TM.Val v1 v2)),
       hle :- (<= r1 r2),
       hq1 :- (TM.Polka (TM.State.evPrecommit s) r1 v1),
       hq2 :- (TM.Polka (TM.State.evPrecommit s) r2 v2)]
      (And (Or (TM.EquivocationBy s TM.Proc.p3) (TM.AmnesiaBy s TM.Proc.p3))
           (Or (TM.EquivocationBy s TM.Proc.p4) (TM.AmnesiaBy s TM.Proc.p4)))
      (have hpolka2 (TM.Polka (TM.State.evPrevote s) r2 v2))
      (exact (TM.ev_precommit_quorum_implies_ev_polka TM.n4f2Tla s r2 v2 hinv hv2 hq2
               (TM.quorum_has_n4f2_corr (fn [q :- TM.Proc] (TM.State.evPrecommit s r2 q v2)) hq2)))
      (obtain [rstar hrstar] := (TM.min_ge (fn [r :- Nat] (TM.Polka (TM.State.evPrevote s) r v2)) r1 r2 hle hpolka2))
      (rcases hrstar with [hr1le [hpolkastar hmin]])
      (rcases hinv with [_ [heq [hlock [hhist [_ hev]]]]])
      (by_cases hreq :- (= Nat rstar r1))
      ;; Case r* = r1: both p3 and p4 equivocate in evPrevote at round r1
      (have hpolka1 (TM.Polka (TM.State.evPrevote s) r1 v1))
      (obtain [c1 hc1] := (TM.quorum_has_n4f2_corr (fn [q :- TM.Proc] (TM.State.evPrecommit s r1 q v1)) hq1))
      (obtain [lr1 hlr1] := (And.right (And.right (hlock c1 (And.left hc1))) r1 v1 hv1 (And.right hev r1 c1 v1 (And.right hc1))))
      (exact (And.right (And.right (And.right hlr1))))
      (have hpolka2_r1 (TM.Polka (TM.State.evPrevote s) r1 v2))
      (exact (Eq.mpr (congrArg (fn [r :- Nat] (TM.Polka (TM.State.evPrevote s) r v2)) (Eq.symm hreq)) hpolkastar))
      (have hn1 (Not (And (TM.State.evPrevote s r1 TM.Proc.p1 v1) (TM.State.evPrevote s r1 TM.Proc.p1 v2))))
      (intro h) (exact (hne (And.left (heq TM.Proc.p1 (Or.inl (Eq.refl TM.Proc.p1))) r1 v1 v2 (And.left hev r1 TM.Proc.p1 v1 (And.left h)) (And.left hev r1 TM.Proc.p1 v2 (And.right h)))))
      (have hn2 (Not (And (TM.State.evPrevote s r1 TM.Proc.p2 v1) (TM.State.evPrevote s r1 TM.Proc.p2 v2))))
      (intro h) (exact (hne (And.left (heq TM.Proc.p2 (Or.inr (Eq.refl TM.Proc.p2))) r1 v1 v2 (And.left hev r1 TM.Proc.p2 v1 (And.left h)) (And.left hev r1 TM.Proc.p2 v2 (And.right h)))))
      (have h34 (And (And (TM.State.evPrevote s r1 TM.Proc.p3 v1) (TM.State.evPrevote s r1 TM.Proc.p3 v2))
                     (And (TM.State.evPrevote s r1 TM.Proc.p4 v1) (TM.State.evPrevote s r1 TM.Proc.p4 v2))))
      (exact (TM.quorum_inter_n4f2 (fn [q :- TM.Proc] (TM.State.evPrevote s r1 q v1))
                                   (fn [q :- TM.Proc] (TM.State.evPrevote s r1 q v2)) hpolka1 hpolka2_r1 hn1 hn2))
      (refine' (And.intro _ _))
      (apply Or.inl) (apply Or.inr) (apply Or.inl) (refine' (Exists.intro r1 _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hne (And.left h34)))
      (apply Or.inl) (apply Or.inr) (apply Or.inl) (refine' (Exists.intro r1 _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hne (And.right h34)))
      ;; Case r1 < r*: both p3 and p4 exhibit AmnesiaBy with witness (r1, r*, v1, v2)
      (have hlt (< r1 rstar)) (omega)
      (have hn1 (Not (And (TM.State.evPrecommit s r1 TM.Proc.p1 v1) (TM.State.evPrevote s rstar TM.Proc.p1 v2))))
      (intro h)
      (obtain [r hr] := (hhist TM.Proc.p1 (Or.inl (Eq.refl TM.Proc.p1)) r1 rstar v1 v2 hv1 hv2 hne hlt
                               (And.right hev r1 TM.Proc.p1 v1 (And.left h)) (And.left hev rstar TM.Proc.p1 v2 (And.right h))))
      (exact (hmin r (And.left hr) (And.left (And.right hr)) (And.right (And.right hr))))
      (have hn2 (Not (And (TM.State.evPrecommit s r1 TM.Proc.p2 v1) (TM.State.evPrevote s rstar TM.Proc.p2 v2))))
      (intro h)
      (obtain [r hr] := (hhist TM.Proc.p2 (Or.inr (Eq.refl TM.Proc.p2)) r1 rstar v1 v2 hv1 hv2 hne hlt
                               (And.right hev r1 TM.Proc.p2 v1 (And.left h)) (And.left hev rstar TM.Proc.p2 v2 (And.right h))))
      (exact (hmin r (And.left hr) (And.left (And.right hr)) (And.right (And.right hr))))
      (have h34 (And (And (TM.State.evPrecommit s r1 TM.Proc.p3 v1) (TM.State.evPrevote s rstar TM.Proc.p3 v2))
                     (And (TM.State.evPrecommit s r1 TM.Proc.p4 v1) (TM.State.evPrevote s rstar TM.Proc.p4 v2))))
      (exact (TM.quorum_inter_n4f2 (fn [q :- TM.Proc] (TM.State.evPrecommit s r1 q v1))
                                   (fn [q :- TM.Proc] (TM.State.evPrevote s rstar q v2)) hq1 hpolkastar hn1 hn2))
      (refine' (And.intro _ _))
      (apply Or.inr) (refine' (Exists.intro r1 _)) (refine' (Exists.intro rstar _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hlt (And.intro hv1 (And.intro hv2 (And.intro hne
        (And.intro (And.left (And.left h34)) (And.intro (And.right (And.left h34)) hmin)))))))
      (apply Or.inr) (refine' (Exists.intro r1 _)) (refine' (Exists.intro rstar _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hlt (And.intro hv1 (And.intro hv2 (And.intro hne
        (And.intro (And.left (And.right h34)) (And.intro (And.right (And.right h34)) hmin))))))))

    ;; n4_f2 TypedInv implies AccountabilityN4F2
    (a/theorem TM.typedInv_implies_n4f2_accountability
      [s :- TM.State, hinv :- (TM.TypedInv TM.n4f2Tla s)]
      (TM.AccountabilityN4F2 s)
      (by_cases hag :- (TM.Agreement TM.n4f2Tla s))
      (exact (Or.inl hag))
      (apply Or.inr)
      ;; Since Agreement fails on corr = {p1, p2}, p1 and p2 must have distinct non-nil decisions
      (by_cases h1n :- (= TM.Val (TM.State.decision s TM.Proc.p1) TM.Val.nilVal))
      ;; If decision p1 = nilVal, Agreement holds (since any two non-nil correct procs must both be p2!)
      (apply TM.absurd) (apply hag) (intro p q hp hq hpn hqn)
      (rcases hp with (or hp1 hp2))
      (subst hp1) (exact (False.elim (hpn h1n)))
      (rcases hq with (or hq1 hq2))
      (subst hq1) (exact (False.elim (hqn h1n)))
      (subst hp2) (subst hq2) (rfl)
      (by_cases h2n :- (= TM.Val (TM.State.decision s TM.Proc.p2) TM.Val.nilVal))
      (apply TM.absurd) (apply hag) (intro p q hp hq hpn hqn)
      (rcases hp with (or hp1 hp2))
      (rcases hq with (or hq1 hq2))
      (subst hp1) (subst hq1) (rfl)
      (subst hq2) (exact (False.elim (hqn h2n)))
      (subst hp2) (exact (False.elim (hpn h2n)))
      (by_cases hdeq :- (= TM.Val (TM.State.decision s TM.Proc.p1) (TM.State.decision s TM.Proc.p2)))
      (apply TM.absurd) (apply hag) (intro p q hp hq hpn hqn)
      (rcases hp with (or hp1 hp2))
      (rcases hq with (or hq1 hq2))
      (subst hp1) (subst hq1) (rfl)
      (subst hp1) (subst hq2) (exact hdeq)
      (rcases hq with (or hq1 hq2))
      (subst hp2) (subst hq1) (exact (Eq.symm hdeq))
      (subst hp2) (subst hq2) (rfl)
      ;; Now decision p1 != nilVal, decision p2 != nilVal, decision p1 != decision p2!
      (have hdec (TM.DecisionInv TM.n4f2Tla s))
      (exact (And.left (And.right (And.right (And.right (And.right hinv))))))
      (have hd1 (And (TM.Valid (TM.State.decision s TM.Proc.p1)) (Exists (fn [r :- Nat] (TM.Polka (TM.State.evPrecommit s) r (TM.State.decision s TM.Proc.p1))))))
      (exact (hdec TM.Proc.p1 (Or.inl (Eq.refl TM.Proc.p1)) h1n))
      (have hd2 (And (TM.Valid (TM.State.decision s TM.Proc.p2)) (Exists (fn [r :- Nat] (TM.Polka (TM.State.evPrecommit s) r (TM.State.decision s TM.Proc.p2))))))
      (exact (hdec TM.Proc.p2 (Or.inr (Eq.refl TM.Proc.p2)) h2n))
      (obtain [r1 hr1] := (And.right hd1))
      (obtain [r2 hr2] := (And.right hd2))
      (rcases (Classical.em (<= r1 r2)) with (or hle hgt))
      (exact (TM.n4f2_conflicting_quorums_imply_faulty_detected s r1 r2
                (TM.State.decision s TM.Proc.p1) (TM.State.decision s TM.Proc.p2)
                hinv (And.left hd1) (And.left hd2) hdeq hle hr1 hr2))
      (have hle2 (<= r2 r1)) (omega)
      (have hne2 (Not (= TM.Val (TM.State.decision s TM.Proc.p2) (TM.State.decision s TM.Proc.p1))))
      (intro hsym) (exact (hdeq (Eq.symm hsym)))
      (exact (TM.n4f2_conflicting_quorums_imply_faulty_detected s r2 r1
                (TM.State.decision s TM.Proc.p2) (TM.State.decision s TM.Proc.p1)
                hinv (And.left hd2) (And.left hd1) hne2 hle2 hr2 hr1)))

    ;; Same Accountability deduction from TM.QntInv (no evPrecommit <= msgsPrecommit needed!)
    (a/theorem TM.real_ev_precommit_quorum_implies_ev_polka
      [inst :- TM.Inst, s :- TM.State, r :- Nat, v :- TM.Val,
       hinv :- (TM.QntInv inst s),
       hv :- (TM.Valid v),
       hq :- (TM.Polka (TM.RealEvPrecommit s) r v),
       hcorr :- (Exists (fn [c :- TM.Proc] (And (TM.Inst.corr inst c) (TM.RealEvPrecommit s r c v))))]
      (TM.Polka (TM.State.evPrevote s) r v)
      (rcases hinv with [_ [_ [hlock _]]])
      (obtain [c hc] := hcorr)
      (obtain [lr hlr] := (And.right (And.right (hlock c (And.left hc))) r v hv (And.left (And.right hc))))
      (exact (And.right (And.right (And.right hlr)))))

    (a/theorem TM.n4f2_qnt_conflicting_quorums_imply_faulty_detected
      [inst :- TM.Inst, hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr),
       s :- TM.State, r1 :- Nat, r2 :- Nat, v1 :- TM.Val, v2 :- TM.Val,
       hinv :- (TM.QntInv inst s),
       hv1 :- (TM.Valid v1), hv2 :- (TM.Valid v2), hne :- (Not (= TM.Val v1 v2)),
       hle :- (<= r1 r2),
       hq1 :- (TM.Polka (TM.RealEvPrecommit s) r1 v1),
       hq2 :- (TM.Polka (TM.RealEvPrecommit s) r2 v2)]
      (And (Or (TM.EquivocationBy s TM.Proc.p3) (TM.AmnesiaBy s TM.Proc.p3))
           (Or (TM.EquivocationBy s TM.Proc.p4) (TM.AmnesiaBy s TM.Proc.p4)))
      (have hc2 (Exists (fn [c :- TM.Proc] (And (TM.Inst.corr inst c) (TM.RealEvPrecommit s r2 c v2)))))
      (obtain [c hc] := (TM.quorum_has_n4f2_corr (fn [q :- TM.Proc] (TM.RealEvPrecommit s r2 q v2)) hq2))
      (refine' (Exists.intro c _))
      (refine' (And.intro _ (And.right hc)))
      (rw [hcorr]) (exact (And.left hc))
      (have hpolka2 (TM.Polka (TM.State.evPrevote s) r2 v2))
      (exact (TM.real_ev_precommit_quorum_implies_ev_polka inst s r2 v2 hinv hv2 hq2 hc2))
      (obtain [rstar hrstar] := (TM.min_ge (fn [r :- Nat] (TM.Polka (TM.State.evPrevote s) r v2)) r1 r2 hle hpolka2))
      (rcases hrstar with [hr1le [hpolkastar hmin]])
      (rcases hinv with [_ [heq [hlock [hhist [_ [hevPv _]]]]]])
      (have hp1c (TM.Inst.corr inst TM.Proc.p1)) (rw [hcorr]) (exact (Or.inl (Eq.refl TM.Proc.p1)))
      (have hp2c (TM.Inst.corr inst TM.Proc.p2)) (rw [hcorr]) (exact (Or.inr (Eq.refl TM.Proc.p2)))
      (by_cases hreq :- (= Nat rstar r1))
      ;; Case r* = r1: both p3 and p4 equivocate in evPrevote at round r1
      (have hpolka1 (TM.Polka (TM.State.evPrevote s) r1 v1))
      (obtain [c1 hc1] := (TM.quorum_has_n4f2_corr (fn [q :- TM.Proc] (TM.RealEvPrecommit s r1 q v1)) hq1))
      (have hc1c (TM.Inst.corr inst c1)) (rw [hcorr]) (exact (And.left hc1))
      (obtain [lr1 hlr1] := (And.right (And.right (hlock c1 hc1c)) r1 v1 hv1 (And.left (And.right hc1))))
      (exact (And.right (And.right (And.right hlr1))))
      (have hpolka2_r1 (TM.Polka (TM.State.evPrevote s) r1 v2))
      (exact (Eq.mpr (congrArg (fn [r :- Nat] (TM.Polka (TM.State.evPrevote s) r v2)) (Eq.symm hreq)) hpolkastar))
      (have hn1 (Not (And (TM.State.evPrevote s r1 TM.Proc.p1 v1) (TM.State.evPrevote s r1 TM.Proc.p1 v2))))
      (intro h) (exact (hne (And.left (heq TM.Proc.p1 hp1c) r1 v1 v2 (hevPv r1 TM.Proc.p1 v1 (And.left h)) (hevPv r1 TM.Proc.p1 v2 (And.right h)))))
      (have hn2 (Not (And (TM.State.evPrevote s r1 TM.Proc.p2 v1) (TM.State.evPrevote s r1 TM.Proc.p2 v2))))
      (intro h) (exact (hne (And.left (heq TM.Proc.p2 hp2c) r1 v1 v2 (hevPv r1 TM.Proc.p2 v1 (And.left h)) (hevPv r1 TM.Proc.p2 v2 (And.right h)))))
      (have h34 (And (And (TM.State.evPrevote s r1 TM.Proc.p3 v1) (TM.State.evPrevote s r1 TM.Proc.p3 v2))
                     (And (TM.State.evPrevote s r1 TM.Proc.p4 v1) (TM.State.evPrevote s r1 TM.Proc.p4 v2))))
      (exact (TM.quorum_inter_n4f2 (fn [q :- TM.Proc] (TM.State.evPrevote s r1 q v1))
                                   (fn [q :- TM.Proc] (TM.State.evPrevote s r1 q v2)) hpolka1 hpolka2_r1 hn1 hn2))
      (refine' (And.intro _ _))
      (apply Or.inl) (apply Or.inr) (apply Or.inl) (refine' (Exists.intro r1 _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hne (And.left h34)))
      (apply Or.inl) (apply Or.inr) (apply Or.inl) (refine' (Exists.intro r1 _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hne (And.right h34)))
      ;; Case r1 < r*: both p3 and p4 exhibit AmnesiaBy with witness (r1, r*, v1, v2)
      (have hlt (< r1 rstar)) (omega)
      (have hn1 (Not (And (TM.RealEvPrecommit s r1 TM.Proc.p1 v1) (TM.State.evPrevote s rstar TM.Proc.p1 v2))))
      (intro h)
      (obtain [r hr] := (hhist TM.Proc.p1 hp1c r1 rstar v1 v2 hv1 hv2 hne hlt
                               (And.left (And.left h)) (hevPv rstar TM.Proc.p1 v2 (And.right h))))
      (exact (hmin r (And.left hr) (And.left (And.right hr)) (And.right (And.right hr))))
      (have hn2 (Not (And (TM.RealEvPrecommit s r1 TM.Proc.p2 v1) (TM.State.evPrevote s rstar TM.Proc.p2 v2))))
      (intro h)
      (obtain [r hr] := (hhist TM.Proc.p2 hp2c r1 rstar v1 v2 hv1 hv2 hne hlt
                               (And.left (And.left h)) (hevPv rstar TM.Proc.p2 v2 (And.right h))))
      (exact (hmin r (And.left hr) (And.left (And.right hr)) (And.right (And.right hr))))
      (have h34 (And (And (TM.RealEvPrecommit s r1 TM.Proc.p3 v1) (TM.State.evPrevote s rstar TM.Proc.p3 v2))
                     (And (TM.RealEvPrecommit s r1 TM.Proc.p4 v1) (TM.State.evPrevote s rstar TM.Proc.p4 v2))))
      (exact (TM.quorum_inter_n4f2 (fn [q :- TM.Proc] (TM.RealEvPrecommit s r1 q v1))
                                   (fn [q :- TM.Proc] (TM.State.evPrevote s rstar q v2)) hq1 hpolkastar hn1 hn2))
      (refine' (And.intro _ _))
      (apply Or.inr) (refine' (Exists.intro r1 _)) (refine' (Exists.intro rstar _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hlt (And.intro hv1 (And.intro hv2 (And.intro hne
        (And.intro (And.right (And.left (And.left h34))) (And.intro (And.right (And.left h34)) hmin)))))))
      (apply Or.inr) (refine' (Exists.intro r1 _)) (refine' (Exists.intro rstar _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hlt (And.intro hv1 (And.intro hv2 (And.intro hne
        (And.intro (And.right (And.left (And.right h34))) (And.intro (And.right (And.right h34)) hmin))))))))

    (a/theorem TM.qntInv_implies_n4f2_accountability
      [inst :- TM.Inst, hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr),
       s :- TM.State, hinv :- (TM.QntInv inst s)]
      (TM.AccountabilityN4F2 s)
      (by_cases hag :- (TM.Agreement TM.n4f2Tla s))
      (exact (Or.inl hag))
      (apply Or.inr)
      (by_cases h1n :- (= TM.Val (TM.State.decision s TM.Proc.p1) TM.Val.nilVal))
      (apply TM.absurd) (apply hag) (intro p q hp hq hpn hqn)
      (rcases hp with (or hp1 hp2))
      (subst hp1) (exact (False.elim (hpn h1n)))
      (rcases hq with (or hq1 hq2))
      (subst hq1) (exact (False.elim (hqn h1n)))
      (subst hp2) (subst hq2) (rfl)
      (by_cases h2n :- (= TM.Val (TM.State.decision s TM.Proc.p2) TM.Val.nilVal))
      (apply TM.absurd) (apply hag) (intro p q hp hq hpn hqn)
      (rcases hp with (or hp1 hp2))
      (rcases hq with (or hq1 hq2))
      (subst hp1) (subst hq1) (rfl)
      (subst hq2) (exact (False.elim (hqn h2n)))
      (subst hp2) (exact (False.elim (hpn h2n)))
      (by_cases hdeq :- (= TM.Val (TM.State.decision s TM.Proc.p1) (TM.State.decision s TM.Proc.p2)))
      (apply TM.absurd) (apply hag) (intro p q hp hq hpn hqn)
      (rcases hp with (or hp1 hp2))
      (rcases hq with (or hq1 hq2))
      (subst hp1) (subst hq1) (rfl)
      (subst hp1) (subst hq2) (exact hdeq)
      (rcases hq with (or hq1 hq2))
      (subst hp2) (subst hq1) (exact (Eq.symm hdeq))
      (subst hp2) (subst hq2) (rfl)
      (have hdec (TM.DecisionInvReal inst s))
      (exact (And.left (And.right (And.right (And.right (And.right hinv))))))
      (have hp1c (TM.Inst.corr inst TM.Proc.p1)) (rw [hcorr]) (exact (Or.inl (Eq.refl TM.Proc.p1)))
      (have hp2c (TM.Inst.corr inst TM.Proc.p2)) (rw [hcorr]) (exact (Or.inr (Eq.refl TM.Proc.p2)))
      (have hd1 (And (TM.Valid (TM.State.decision s TM.Proc.p1)) (Exists (fn [r :- Nat] (TM.Polka (TM.RealEvPrecommit s) r (TM.State.decision s TM.Proc.p1))))))
      (exact (hdec TM.Proc.p1 hp1c h1n))
      (have hd2 (And (TM.Valid (TM.State.decision s TM.Proc.p2)) (Exists (fn [r :- Nat] (TM.Polka (TM.RealEvPrecommit s) r (TM.State.decision s TM.Proc.p2))))))
      (exact (hdec TM.Proc.p2 hp2c h2n))
      (obtain [r1 hr1] := (And.right hd1))
      (obtain [r2 hr2] := (And.right hd2))
      (rcases (Classical.em (<= r1 r2)) with (or hle hgt))
      (exact (TM.n4f2_qnt_conflicting_quorums_imply_faulty_detected inst hcorr s r1 r2
                (TM.State.decision s TM.Proc.p1) (TM.State.decision s TM.Proc.p2)
                hinv (And.left hd1) (And.left hd2) hdeq hle hr1 hr2))
      (have hle2 (<= r2 r1)) (omega)
      (have hne2 (Not (= TM.Val (TM.State.decision s TM.Proc.p2) (TM.State.decision s TM.Proc.p1))))
      (intro hsym) (exact (hdeq (Eq.symm hsym)))
      (exact (TM.n4f2_qnt_conflicting_quorums_imply_faulty_detected inst hcorr s r2 r1
                (TM.State.decision s TM.Proc.p2) (TM.State.decision s TM.Proc.p1)
                hinv (And.left hd2) (And.left hd1) hne2 hle2 hr2 hr1)))])

;; ── Inductive preservation of QntInv & TypedInv (Init + all 10 Tendermint actions) ───────

(def ^:private induction-forms
  '[;; Standalone 0-axiom inductive invariant: faulty processes never emit nilVal prevotes
    (a/theorem TM.noFaultyNilPrevote_init
      [inst :- TM.Inst, s :- TM.State, hinit :- (TM.Init inst s)]
      (TM.NoFaultyNilPrevote inst s)
      (rcases hinit with [_ [[_ [hnil _]] _]])
      (intro r q h) (exact (False.elim (hnil r q h))))

    (a/theorem TM.noFaultyNilPrevote_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State,
       hinv :- (TM.NoFaultyNilPrevote inst s), htr :- (TM.StepRel inst s s')]
      (TM.NoFaultyNilPrevote inst s')
      (cases htr)
      ;; 1. InsertProposal
      (rename_i p v hc hv hs hp hnoDup hround hstep hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepc)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h))
      ;; 2. UponProposalInPropose
      (rename_i p v mid hc hv hs hprop hmid hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpvIff hpc hevpr hepv hepc)
      (intro r q h) (rcases (Iff.mp (hpvIff r q TM.Val.nilVal) h) with (or ho [_ [hqeq _]]))
      (exact (hinv r q ho)) (subst hqeq) (exact hc)
      ;; 3. UponProposalInProposeAndPrevote
      (rename_i p v vr mid hc hv hs hvr hprop hpolka hmid hround hstepP hstepO hdec hlv hlr hvv hvrF hmpr hpvIff hpc hevpr hepvIff hepc)
      (intro r q h) (rcases (Iff.mp (hpvIff r q TM.Val.nilVal) h) with (or ho [_ [hqeq _]]))
      (exact (hinv r q ho)) (subst hqeq) (exact hc)
      ;; 4. UponQuorumOfPrevotesAny
      (rename_i p ev hc hs hevSub hq hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpcIff hevpr hepvIff hepc)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h))
      ;; 5a. UponProposalInPrevoteLock
      (rename_i p v vr hc hv hs hprop hpolka hround hstepP hstepO hdec hlvP hlvO hlrP hlrO hvvP hvvO hvrP hvrO hmpr hpv hpcIff hevpr hepvIff hepc)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h))
      ;; 5b. UponProposalInCommitValid
      (rename_i p v vr hc hv hs hprop hpolka hround hstep hdec hlv hlr hvvP hvvO hvrP hvrO hmpr hpv hpc hevpr hepvIff hepc)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h))
      ;; 6. UponQuorumOfPrecommitsAny
      (rename_i p ev hc hnd hevSub hq hroundP hroundO hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepcIff)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h))
      ;; 7. UponProposalInPrecommitNoDecision
      (rename_i p v r vr hc hv hnd hprop hquorum hround hstepP hstepO hdecP hdecO hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepcIff)
      (intro r0 q h) (rw [hpv] at h) (exact (hinv r0 q h))
      ;; 8. OnTimeoutPropose
      (rename_i p hc hs hnp hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpvIff hpc hevpr hepv hepc)
      (intro r q h) (rcases (Iff.mp (hpvIff r q TM.Val.nilVal) h) with (or ho [_ [hqeq _]]))
      (exact (hinv r q ho)) (subst hqeq) (exact hc)
      ;; 9. OnQuorumOfNilPrevotes
      (rename_i p hc hs hpolka hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpcIff hevpr hepv hepc)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h))
      ;; 10. OnRoundCatchup
      (rename_i p r' evPr evPv evPc hc hnd hgt hevPrSub hevPvSub hevPcSub ht1 hroundP hroundO hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepc)
      (intro r q h) (rw [hpv] at h) (exact (hinv r q h)))

    (a/theorem TM.noFaultyNilPrevote_inductive [inst :- TM.Inst]
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst) (fn [_ :- Unit, s :- TM.State] (TM.NoFaultyNilPrevote inst s)))
      (exact (Writ.RTS.invariant_of_inductive Unit TM.State Unit (TM.rts inst)
               (fn [_ :- Unit, s :- TM.State] (TM.NoFaultyNilPrevote inst s))
               (fn [_ :- Unit, s :- TM.State, _ :- True, hinit :- (TM.Init inst s)] (TM.noFaultyNilPrevote_init inst s hinit))
               (fn [_ :- Unit, s :- TM.State, _ :- Unit, s' :- TM.State, _ :- True, hinv :- (TM.NoFaultyNilPrevote inst s), htr :- (TM.StepRel inst s s')]
                 (TM.noFaultyNilPrevote_step inst s s' hinv htr)))))

    ;; At n4_f2 (both TM.n4f2QntBug and TM.n4f2Tla), no reachable state ever has a nil-prevote quorum!
    (a/theorem TM.n4f2_no_nil_quorum
      [inst :- TM.Inst, hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr)]
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst) (fn [_ :- Unit, s :- TM.State] (TM.NoNilQuorum s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts inst)
               (fn [_ :- Unit, s :- TM.State] (TM.NoFaultyNilPrevote inst s))
               (fn [_ :- Unit, s :- TM.State] (TM.NoNilQuorum s))
               (TM.noFaultyNilPrevote_inductive inst)
               (fn [_ :- Unit, s :- TM.State, h :- (TM.NoFaultyNilPrevote inst s)]
                 (TM.n4f2_noFaultyNilPrevote_implies_noNilQuorum inst s hcorr h)))))

    ;; Standalone inductive invariant for TLA+ evidence: evPrecommit <= msgsPrecommit
    (a/theorem TM.evPrecommitSubMsgs_init
      [inst :- TM.Inst, s :- TM.State, hinit :- (TM.Init inst s)]
      (TM.EvPrecommitSubMsgs s)
      (rcases hinit with [_ [_ [_ [_ hepc]]]])
      (intro r p v h) (exact (False.elim (hepc r p v h))))

    (a/theorem TM.evPrecommitSubMsgs_step
      [inst :- TM.Inst, htla :- (= Bool (TM.Inst.tlaEvidence inst) Bool.true),
       s :- TM.State, s' :- TM.State,
       hinv :- (TM.EvPrecommitSubMsgs s), htr :- (TM.StepRel inst s s')]
      (TM.EvPrecommitSubMsgs s')
      (cases htr)
      ;; 1. InsertProposal
      (rename_i p v hc hv hs hp hnoDup hround hstep hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepc)
      (intro r q w h) (rw [hpc]) (rw [hepc] at h) (exact (hinv r q w h))
      ;; 2. UponProposalInPropose
      (rename_i p v mid hc hv hs hprop hmid hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpvIff hpc hevpr hepv hepc)
      (intro r q w h) (rw [hpc]) (rw [hepc] at h) (exact (hinv r q w h))
      ;; 3. UponProposalInProposeAndPrevote
      (rename_i p v vr mid hc hv hs hvr hprop hpolka hmid hround hstepP hstepO hdec hlv hlr hvv hvrF hmpr hpvIff hpc hevpr hepvIff hepc)
      (intro r q w h) (rw [hpc]) (rw [hepc] at h) (exact (hinv r q w h))
      ;; 4. UponQuorumOfPrevotesAny
      (rename_i p ev hc hs hevSub hq hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpcIff hevpr hepvIff hepc)
      (intro r q w h) (rw [hepc] at h) (exact (Iff.mpr (hpcIff r q w) (Or.inl (hinv r q w h))))
      ;; 5a. UponProposalInPrevoteLock
      (rename_i p v vr hc hv hs hprop hpolka hround hstepP hstepO hdec hlvP hlvO hlrP hlrO hvvP hvvO hvrP hvrO hmpr hpv hpcIff hevpr hepvIff hepc)
      (intro r q w h) (rw [hepc] at h) (exact (Iff.mpr (hpcIff r q w) (Or.inl (hinv r q w h))))
      ;; 5b. UponProposalInCommitValid
      (rename_i p v vr hc hv hs hprop hpolka hround hstep hdec hlv hlr hvvP hvvO hvrP hvrO hmpr hpv hpc hevpr hepvIff hepc)
      (intro r q w h) (rw [hpc]) (rw [hepc] at h) (exact (hinv r q w h))
      ;; 6. UponQuorumOfPrecommitsAny
      (rename_i p ev hc hnd hevSub hq hroundP hroundO hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepcIff)
      (intro r q w h) (rw [hpc])
      (rcases (Iff.mp (hepcIff r q w) h) with (or ho [hrr hevw]))
      (exact (hinv r q w ho)) (subst hrr) (exact (hevSub q w hevw))
      ;; 7. UponProposalInPrecommitNoDecision
      (rename_i p v r vr hc hv hnd hprop hquorum hround hstepP hstepO hdecP hdecO hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepcIff)
      (intro r0 q w h) (rw [hpc])
      (rcases (Iff.mp (hepcIff r0 q w) h) with (or ho [hrr [hww hmpc]]))
      (exact (hinv r0 q w ho)) (subst hrr) (subst hww) (exact hmpc)
      ;; 8. OnTimeoutPropose
      (rename_i p hc hs hnp hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpvIff hpc hevpr hepv hepc)
      (intro r q w h) (rw [hpc]) (rw [hepc] at h) (exact (hinv r q w h))
      ;; 9. OnQuorumOfNilPrevotes
      (rename_i p hc hs hpolka hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpcIff hevpr hepv hepc)
      (intro r q w h) (rw [hepc] at h) (exact (Iff.mpr (hpcIff r q w) (Or.inl (hinv r q w h))))
      ;; 10. OnRoundCatchup (uses htla : tlaEvidence = true)
      (rename_i p r' evPr evPv evPc hc hnd hgt hevPrSub hevPvSub hevPcSub ht1 hroundP hroundO hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepc)
      (intro r q w h) (rw [hpc])
      (have h0 (Iff (TM.State.evPrecommit s' r q w) (Or (TM.State.evPrecommit s r q w) (And (= Nat r r') (match (TM.Inst.tlaEvidence inst) Bool.true (evPc q w) Bool.false (evPv q w))))))
      (exact (hepc r q w)) (rw [htla] at h0)
      (rcases (Iff.mp h0 h) with (or ho [hrr hevw]))
      (exact (hinv r q w ho)) (subst hrr) (exact (hevPcSub q w hevw)))

    (a/theorem TM.evPrecommitSubMsgs_inductive
      [inst :- TM.Inst, htla :- (= Bool (TM.Inst.tlaEvidence inst) Bool.true)]
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst) (fn [_ :- Unit, s :- TM.State] (TM.EvPrecommitSubMsgs s)))
      (exact (Writ.RTS.invariant_of_inductive Unit TM.State Unit (TM.rts inst)
               (fn [_ :- Unit, s :- TM.State] (TM.EvPrecommitSubMsgs s))
               (fn [_ :- Unit, s :- TM.State, _ :- True, hinit :- (TM.Init inst s)] (TM.evPrecommitSubMsgs_init inst s hinit))
               (fn [_ :- Unit, s :- TM.State, _ :- Unit, s' :- TM.State, _ :- True, hinv :- (TM.EvPrecommitSubMsgs s), htr :- (TM.StepRel inst s s')]
                 (TM.evPrecommitSubMsgs_step inst htla s s' hinv htr)))))

    (a/theorem TM.map_eq_imp
      [m1 :- (=> Nat TM.Proc TM.Val Prop), m2 :- (=> Nat TM.Proc TM.Val Prop),
       heq :- (= (=> Nat TM.Proc TM.Val Prop) m1 m2),
       r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (m2 r q w)]
      (m1 r q w)
      (rw [heq]) (exact h))

    (a/theorem TM.map_eq_imp_rev
      [m1 :- (=> Nat TM.Proc TM.Val Prop), m2 :- (=> Nat TM.Proc TM.Val Prop),
       heq :- (= (=> Nat TM.Proc TM.Val Prop) m1 m2),
       r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (m1 r q w)]
      (m2 r q w)
      (rw [heq] at h) (exact h))

    ;; Base case: Init implies QntInv for every instance
    (a/theorem TM.qntInv_init
      [inst :- TM.Inst, s :- TM.State, hinit :- (TM.Init inst s)]
      (TM.QntInv inst s)
      (have hnoNil (TM.NoFaultyNilPrevote inst s)) (exact (TM.noFaultyNilPrevote_init inst s hinit))
      (rcases hinit with [hcorr [_ [_ [hepv _]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hnoNil)))))))
      ;; 1. NoFuture
      (intro p hc)
      (rcases (hcorr p hc) with [_ [_ [_ [_ [_ [_ [_ [_ [hpv hpc]]]]]]]]])
      (refine' (And.intro _ (And.intro _ _)))
      (intro r v _) (exact (And.intro (hpv r v) (hpc r v)))
      (intro v _) (exact (And.intro (hpv (TM.State.round s p) v) (hpc (TM.State.round s p) v)))
      (intro v _) (exact (hpc (TM.State.round s p) v))
      ;; 2. NoCorrEquiv
      (intro p hc)
      (rcases (hcorr p hc) with [_ [_ [_ [_ [_ [_ [_ [_ [hpv hpc]]]]]]]]])
      (refine' (And.intro _ _))
      (intro r v1 v2 h1 _) (exact (False.elim (hpv r v1 h1)))
      (intro r v1 v2 h1 _) (exact (False.elim (hpc r v1 h1)))
      ;; 3. LockInv
      (intro p hc)
      (rcases (hcorr p hc) with [_ [_ [_ [hlv [hlr [_ [_ [_ [_ hpc]]]]]]]]])
      (refine' (And.intro _ (And.intro _ _)))
      (intro _) (exact hlv)
      (intro lr hlrSome) (rw [hlr] at hlrSome) (cases hlrSome)
      (intro r1 v1 _ hpc1) (exact (False.elim (hpc r1 v1 hpc1)))
      ;; 4. LockHistory
      (intro p hc r1 r2 v1 v2 _ _ _ _ hpc1 _)
      (rcases (hcorr p hc) with [_ [_ [_ [_ [_ [_ [_ [_ [_ hpc]]]]]]]]])
      (exact (False.elim (hpc r1 v1 hpc1)))
      ;; 5. DecisionInvReal
      (intro p hc hne)
      (rcases (hcorr p hc) with [_ [_ [hdec _]]])
      (exact (False.elim (hne hdec)))
      ;; 6. EvPrevoteSubMsgs
      (intro r p v h) (exact (False.elim (hepv r p v h))))

    ;; Shared lemma A: pure evidence growth (state + msgsPrevote/msgsPrecommit unchanged)
    (a/theorem TM.qntInv_ev_mono
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State,
       hinv :- (TM.QntInv inst s),
       hround :- (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s)),
       hstep :- (= (=> TM.Proc TM.Step) (TM.State.step s') (TM.State.step s)),
       hdec :- (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s)),
       hlv :- (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s)),
       hlr :- (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s)),
       hpv :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s)),
       hpc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s)),
       hepvOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))),
       hepcOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrecommit s r q w) (TM.State.evPrecommit s' r q w))),
       hevPv' :- (TM.EvPrevoteSubMsgs s'),
       hnoNil' :- (TM.NoFaultyNilPrevote inst s')]
      (TM.QntInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hevPv' hnoNil')))))))
      ;; NoFuture
      (intro p hc) (rw [hround hstep hpv hpc]) (exact (hnf p hc))
      ;; NoCorrEquiv
      (intro p hc) (rw [hpv hpc]) (exact (heq p hc))
      ;; LockInv
      (intro p hc) (rw [hround hstep hlv hlr hpc])
      (rcases (hlock p hc) with [hnone [hsome hpcL]])
      (refine' (And.intro hnone (And.intro _ _)))
      (intro lr hlrS)
      (rcases (hsome lr hlrS) with [hle [hst [hv hpolka]]])
      (exact (And.intro hle (And.intro hst (And.intro hv (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s p) (fn [q :- TM.Proc] (hepvOld lr q (TM.State.lockedVal s p))) hpolka)))))
      (intro r1 v1 hv1 hpc1)
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hpc1))
      (rcases hlr1 with [hlrEq [hrle [hveq hpolka]]])
      (refine' (Exists.intro lr _))
      (exact (And.intro hlrEq (And.intro hrle (And.intro hveq (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [q :- TM.Proc] (hepvOld r1 q v1)) hpolka)))))
      ;; LockHistory
      (intro p hc r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2)
      (rw [hpc] at hpc1) (rw [hpv] at hpv2)
      (obtain [r hr] := (hhist p hc r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2))
      (rcases hr with [h1 [h2 hpolka]])
      (refine' (Exists.intro r _))
      (exact (And.intro h1 (And.intro h2 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r v2 (fn [q :- TM.Proc] (hepvOld r q v2)) hpolka))))
      ;; DecisionInvReal
      (intro p hc hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci p hc hne) with [hv hex])
      (obtain [r hr] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.RealEvPrecommit s') r (TM.State.decision s p)
               (fn [q :- TM.Proc, h :- (TM.RealEvPrecommit s r q (TM.State.decision s p))]
                 (And.intro (TM.map_eq_imp (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s) hpc r q (TM.State.decision s p) (And.left h))
                            (hepcOld r q (TM.State.decision s p) (And.right h))))
               hr)))

    ;; Shared lemma B: prevote broadcast from step = propose -> prevote
    ;; Covers UponProposalInPropose, UponProposalInProposeAndPrevote, and OnTimeoutPropose.
    (a/theorem TM.qntInv_prevote_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State, p :- TM.Proc, mid :- TM.Val,
       hinv :- (TM.QntInv inst s),
       hc :- (TM.Inst.corr inst p),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.propose),
       hround :- (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s)),
       hstepP :- (= TM.Step (TM.State.step s' p) TM.Step.prevote),
       hstepO :- (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q)))),
       hdec :- (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s)),
       hlv :- (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s)),
       hlr :- (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s)),
       hpv :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (=> (TM.State.msgsPrevote s' r q w)
                    (Or (TM.State.msgsPrevote s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w mid)))))),
       hpc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s)),
       hepvOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))),
       hepc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s)),
       hevPv' :- (TM.EvPrevoteSubMsgs s'),
       hnoNil' :- (TM.NoFaultyNilPrevote inst s'),
       hnewHist :- (forall [r1 :- Nat, v1 :- TM.Val]
                     (=> (TM.Valid v1) (TM.Valid mid) (Not (= TM.Val v1 mid)) (< r1 (TM.State.round s p))
                         (TM.State.msgsPrecommit s r1 p v1)
                         (Exists (fn [r :- Nat] (And (<= r1 r) (And (< r (TM.State.round s p)) (TM.Polka (TM.State.evPrevote s') r mid)))))))]
      (TM.QntInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hevPv' hnoNil')))))))
      ;; 1. NoFuture
      (intro q hcq) (rw [hround hpc])
      (refine' (And.intro _ (And.intro _ _)))
      ;; r > round q
      (intro r v hgt)
      (refine' (And.intro _ (And.right ((And.left (hnf q hcq)) r v hgt))))
      (intro hpv')
      (rcases (hpv r q v hpv') with (or hold [hreq [hqeq _]]))
      (exact ((And.left ((And.left (hnf q hcq)) r v hgt)) hold))
      (subst hqeq) (omega)
      ;; step' q = propose
      (intro v hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.propose)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (refine' (And.intro _ (And.right ((And.left (And.right (hnf q hcq))) v hstS))))
      (intro hpv')
      (rcases (hpv (TM.State.round s q) q v hpv') with (or hold [_ [hqeq _]]))
      (exact ((And.left ((And.left (And.right (hnf q hcq))) v hstS)) hold))
      (exact (hqp hqeq))
      ;; step' q = prevote -> no precommit at round q
      (intro v hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (exact (And.right ((And.left (And.right (hnf q hcq))) v hs)))
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.prevote)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (exact ((And.right (And.right (hnf q hcq))) v hstS))
      ;; 2. NoCorrEquiv
      (intro q hcq) (rw [hpc])
      (refine' (And.intro _ (And.right (heq q hcq))))
      (intro r v1 v2 h1 h2)
      (rcases (hpv r q v1 h1) with (or h1o [hr1 [hq1 hv1]]))
      (rcases (hpv r q v2 h2) with (or h2o [hr2 [hq2 hv2]]))
      (exact ((And.left (heq q hcq)) r v1 v2 h1o h2o))
      (subst hq2) (subst hr2) (exact (False.elim ((And.left ((And.left (And.right (hnf q hc))) v1 hs)) h1o)))
      (rcases (hpv r q v2 h2) with (or h2o [_ [_ hv2]]))
      (subst hq1) (subst hr1) (exact (False.elim ((And.left ((And.left (And.right (hnf q hc))) v2 hs)) h2o)))
      (rw [hv1 hv2])
      ;; 3. LockInv
      (intro q hcq) (rw [hround hlv hlr hpc])
      (rcases (hlock q hcq) with [hnone [hsome hpcL]])
      (refine' (And.intro hnone (And.intro _ _)))
      (intro lr hlrS)
      (rcases (hsome lr hlrS) with [hle [hst [hv hpolka]]])
      (refine' (And.intro hle (And.intro _ (And.intro hv (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s q) (fn [x :- TM.Proc] (hepvOld lr x (TM.State.lockedVal s q))) hpolka)))))
      (intro hst')
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (exact (hst (Or.inl hs)))
      (rcases hst' with (or hpr hpvS))
      (rw [(hstepO q hqp)] at hpr) (exact (hst (Or.inl hpr)))
      (rw [(hstepO q hqp)] at hpvS) (exact (hst (Or.inr hpvS)))
      (intro r1 v1 hv1 hpc1)
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hpc1))
      (rcases hlr1 with [hlrEq [hrle [hveq hpolka]]])
      (refine' (Exists.intro lr _))
      (exact (And.intro hlrEq (And.intro hrle (And.intro hveq (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [x :- TM.Proc] (hepvOld r1 x v1)) hpolka)))))
      ;; 4. LockHistory
      (intro q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2)
      (rw [hpc] at hpc1)
      (rcases (hpv r2 q v2 hpv2) with (or hold [hr2 [hqeq hv2eq]]))
      (obtain [r hr] := (hhist q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hold))
      (rcases hr with [h1 [h2 hpolka]])
      (refine' (Exists.intro r _))
      (exact (And.intro h1 (And.intro h2 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r v2 (fn [x :- TM.Proc] (hepvOld r x v2)) hpolka))))
      (subst hqeq) (subst hr2) (subst hv2eq)
      (exact (hnewHist r1 v1 hv1 hv2 hne hlt hpc1))
      ;; 5. DecisionInvReal
      (intro q hcq hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci q hcq hne) with [hv hex])
      (obtain [r hr] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.RealEvPrecommit s') r (TM.State.decision s q)
               (fn [x :- TM.Proc, h :- (TM.RealEvPrecommit s r x (TM.State.decision s q))]
                 (And.intro (TM.map_eq_imp (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s) hpc r x (TM.State.decision s q) (And.left h))
                            (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc r x (TM.State.decision s q) (And.right h))))
               hr)))

    ;; Shared lemma C: nil precommit broadcast from step = prevote -> precommit
    ;; Covers UponQuorumOfPrevotesAny and OnQuorumOfNilPrevotes (when tlaEvidence = true).
    (a/theorem TM.qntInv_nil_precommit_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State, p :- TM.Proc,
       hinv :- (TM.QntInv inst s),
       hc :- (TM.Inst.corr inst p),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.prevote),
       hround :- (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s)),
       hstepP :- (= TM.Step (TM.State.step s' p) TM.Step.precommit),
       hstepO :- (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q)))),
       hdec :- (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s)),
       hlv :- (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s)),
       hlr :- (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s)),
       hpv :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s)),
       hpc :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (=> (TM.State.msgsPrecommit s' r q w)
                    (Or (TM.State.msgsPrecommit s r q w)
                        (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))),
       hpcOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.msgsPrecommit s r q w) (TM.State.msgsPrecommit s' r q w))),
       hepvOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))),
       hepc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s)),
       hevPv' :- (TM.EvPrevoteSubMsgs s'),
       hnoNil' :- (TM.NoFaultyNilPrevote inst s')]
      (TM.QntInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hevPv' hnoNil')))))))
      ;; 1. NoFuture
      (intro q hcq) (rw [hround hpv])
      (refine' (And.intro _ (And.intro _ _)))
      (intro r v hgt)
      (refine' (And.intro (And.left ((And.left (hnf q hcq)) r v hgt)) _))
      (intro hpc')
      (rcases (hpc r q v hpc') with (or hold [hreq [hqeq _]]))
      (exact ((And.right ((And.left (hnf q hcq)) r v hgt)) hold))
      (subst hqeq) (omega)
      (intro v hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.propose)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (refine' (And.intro (And.left ((And.left (And.right (hnf q hcq))) v hstS)) _))
      (intro hpc')
      (rcases (hpc (TM.State.round s q) q v hpc') with (or hold [_ [hqeq _]]))
      (exact ((And.right ((And.left (And.right (hnf q hcq))) v hstS)) hold))
      (exact (hqp hqeq))
      (intro v hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.prevote)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (intro hpc')
      (rcases (hpc (TM.State.round s q) q v hpc') with (or hold [_ [hqeq _]]))
      (exact ((And.right (And.right (hnf q hcq))) v hstS hold))
      (exact (hqp hqeq))
      ;; 2. NoCorrEquiv
      (intro q hcq) (rw [hpv])
      (refine' (And.intro (And.left (heq q hcq)) _))
      (intro r v1 v2 h1 h2)
      (rcases (hpc r q v1 h1) with (or h1o [hr1 [hq1 hv1]]))
      (rcases (hpc r q v2 h2) with (or h2o [hr2 [hq2 hv2]]))
      (exact ((And.right (heq q hcq)) r v1 v2 h1o h2o))
      (subst hq2) (subst hr2) (exact (False.elim ((And.right (And.right (hnf q hc))) v1 hs h1o)))
      (rcases (hpc r q v2 h2) with (or h2o [_ [_ hv2]]))
      (subst hq1) (subst hr1) (exact (False.elim ((And.right (And.right (hnf q hc))) v2 hs h2o)))
      (rw [hv1 hv2])
      ;; 3. LockInv
      (intro q hcq) (rw [hround hlv hlr])
      (rcases (hlock q hcq) with [hnone [hsome hpcL]])
      (refine' (And.intro hnone (And.intro _ _)))
      (intro lr hlrS)
      (rcases (hsome lr hlrS) with [hle [hst [hv hpolka]]])
      (refine' (And.intro hle (And.intro _ (And.intro hv (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s q) (fn [x :- TM.Proc] (hepvOld lr x (TM.State.lockedVal s q))) hpolka)))))
      (intro hst')
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rcases hst' with (or h1 h2)) (rw [hstepP] at h1) (cases h1) (rw [hstepP] at h2) (cases h2)
      (rcases hst' with (or h1 h2))
      (rw [(hstepO q hqp)] at h1) (exact (hst (Or.inl h1)))
      (rw [(hstepO q hqp)] at h2) (exact (hst (Or.inr h2)))
      (intro r1 v1 hv1 hpc1)
      (rcases (hpc r1 q v1 hpc1) with (or hold [_ [_ hnil]]))
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hold))
      (rcases hlr1 with [hlrEq [hrle [hveq hpolka]]])
      (refine' (Exists.intro lr _))
      (exact (And.intro hlrEq (And.intro hrle (And.intro hveq (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [x :- TM.Proc] (hepvOld r1 x v1)) hpolka)))))
      (subst hnil) (exact (False.elim (TM.not_valid_nilVal hv1)))
      ;; 4. LockHistory
      (intro q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2)
      (rw [hpv] at hpv2)
      (rcases (hpc r1 q v1 hpc1) with (or hold [_ [_ hnil]]))
      (obtain [r hr] := (hhist q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hold hpv2))
      (rcases hr with [h1 [h2 hpolka]])
      (refine' (Exists.intro r _))
      (exact (And.intro h1 (And.intro h2 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r v2 (fn [x :- TM.Proc] (hepvOld r x v2)) hpolka))))
      (subst hnil) (exact (False.elim (TM.not_valid_nilVal hv1)))
      ;; 5. DecisionInvReal
      (intro q hcq hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci q hcq hne) with [hv hex])
      (obtain [r hr] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.RealEvPrecommit s') r (TM.State.decision s q)
               (fn [x :- TM.Proc, h :- (TM.RealEvPrecommit s r x (TM.State.decision s q))]
                 (And.intro (hpcOld r x (TM.State.decision s q) (And.left h))
                            (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc r x (TM.State.decision s q) (And.right h))))
               hr)))

    ;; Shared lemma D: round advance (StartRound to r' > round p, step' p = propose)
    ;; Covers UponQuorumOfPrecommitsAny and OnRoundCatchup (for BOTH TLA+ and .qnt!).
    (a/theorem TM.qntInv_advance_round_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State, p :- TM.Proc, r' :- Nat,
       hinv :- (TM.QntInv inst s),
       hc :- (TM.Inst.corr inst p),
       hgt :- (< (TM.State.round s p) r'),
       hroundP :- (= Nat (TM.State.round s' p) r'),
       hroundO :- (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= Nat (TM.State.round s' q) (TM.State.round s q)))),
       hstepP :- (= TM.Step (TM.State.step s' p) TM.Step.propose),
       hstepO :- (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q)))),
       hdec :- (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s)),
       hlv :- (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s)),
       hlr :- (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s)),
       hpv :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s)),
       hpc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s)),
       hepvOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))),
       hepcOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrecommit s r q w) (TM.State.evPrecommit s' r q w))),
       hevPv' :- (TM.EvPrevoteSubMsgs s'),
       hnoNil' :- (TM.NoFaultyNilPrevote inst s')]
      (TM.QntInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hevPv' hnoNil')))))))
      ;; 1. NoFuture
      (intro q hcq) (rw [hpv hpc])
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hroundP hstepP])
      (refine' (And.intro _ (And.intro _ _)))
      (intro r v hrgt) (have hgt2 (< (TM.State.round s q) r)) (omega) (exact ((And.left (hnf q hcq)) r v hgt2))
      (intro v _) (exact ((And.left (hnf q hcq)) r' v hgt))
      (intro v hst) (cases hst)
      (rw [(hroundO q hqp) (hstepO q hqp)]) (exact (hnf q hcq))
      ;; 2. NoCorrEquiv
      (intro q hcq) (rw [hpv hpc]) (exact (heq q hcq))
      ;; 3. LockInv
      (intro q hcq) (rw [hlv hlr hpc])
      (rcases (hlock q hcq) with [hnone [hsome hpcL]])
      (refine' (And.intro hnone (And.intro _ _)))
      (intro lr hlrS)
      (rcases (hsome lr hlrS) with [hle [hst [hv hpolka]]])
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hroundP])
      (refine' (And.intro _ (And.intro _ (And.intro hv (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s q) (fn [x :- TM.Proc] (hepvOld lr x (TM.State.lockedVal s q))) hpolka)))))
      (omega)
      (intro _) (omega)
      (rw [(hroundO q hqp) (hstepO q hqp)])
      (exact (And.intro hle (And.intro hst (And.intro hv (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s q) (fn [x :- TM.Proc] (hepvOld lr x (TM.State.lockedVal s q))) hpolka)))))
      (intro r1 v1 hv1 hpc1)
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hpc1))
      (rcases hlr1 with [hlrEq [hrle [hveq hpolka]]])
      (refine' (Exists.intro lr _))
      (exact (And.intro hlrEq (And.intro hrle (And.intro hveq (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [x :- TM.Proc] (hepvOld r1 x v1)) hpolka)))))
      ;; 4. LockHistory
      (intro q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2)
      (rw [hpc] at hpc1) (rw [hpv] at hpv2)
      (obtain [r hr] := (hhist q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2))
      (rcases hr with [h1 [h2 hpolka]])
      (refine' (Exists.intro r _))
      (exact (And.intro h1 (And.intro h2 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r v2 (fn [x :- TM.Proc] (hepvOld r x v2)) hpolka))))
      ;; 5. DecisionInvReal
      (intro q hcq hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci q hcq hne) with [hv hex])
      (obtain [r hr] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.RealEvPrecommit s') r (TM.State.decision s q)
               (fn [x :- TM.Proc, h :- (TM.RealEvPrecommit s r x (TM.State.decision s q))]
                 (And.intro (TM.map_eq_imp (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s) hpc r x (TM.State.decision s q) (And.left h))
                            (hepcOld r x (TM.State.decision s q) (And.right h))))
               hr)))

    ;; Inductive step: ALL 11 constructors of TM.StepRel preserve TM.QntInv whenever either
    ;; tlaEvidence = true OR corr = TM.n4f2Corr (where OnQuorumOfNilPrevotes is unreachable!).
    (a/theorem TM.qntInv_step
      [inst :- TM.Inst,
       hmode :- (Or (= Bool (TM.Inst.tlaEvidence inst) Bool.true)
                    (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr)),
       s :- TM.State, s' :- TM.State,
       hinv :- (TM.QntInv inst s), htr :- (TM.StepRel inst s s')]
      (TM.QntInv inst s')
      (have hnoNil' (TM.NoFaultyNilPrevote inst s'))
      (exact (TM.noFaultyNilPrevote_step inst s s' (And.right (And.right (And.right (And.right (And.right (And.right hinv)))))) htr))
      (cases htr)
      ;; 1. InsertProposal
      (rename_i p v hc hv hs hp hnoDup hround hstep hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepc)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (intro r q w h) (rw [hpv]) (rw [hepv] at h)
      (exact ((And.left (And.right (And.right (And.right (And.right (And.right hinv)))))) r q w h))
      (exact (TM.qntInv_ev_mono inst s s' hinv hround hstep hdec hlv hlr hpv hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc)
               hevPv' hnoNil'))
      ;; 2. UponProposalInPropose
      (rename_i p v mid hc hv hs hprop hmid hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpvIff hpc hevpr hepv hepc)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (intro r q w h) (rw [hepv] at h)
      (exact (Iff.mpr (hpvIff r q w) (Or.inl ((And.left (And.right (And.right (And.right (And.right (And.right hinv)))))) r q w h))))
      (apply (TM.qntInv_prevote_step inst s s' p mid hinv hc hs hround hstepP hstepO hdec hlv hlr
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrevote s' r q w)] (Iff.mp (hpvIff r q w) h))
               hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               hepc hevPv' hnoNil'))
      (intro r1 v1 hv1 hvmid hne hlt hpc1)
      (rcases hmid with (or [[_ hlockCond] hmidv] [_ hmidNil]))
      (have hlockP (TM.LockInv inst s)) (exact (And.left (And.right (And.right hinv))))
      (rcases (hlockP p hc) with [_ [hsome hpcL]])
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hpc1))
      (rcases hlr1 with [hlrEq [hr1le [hveq _]]])
      (rcases hlockCond with (or hnone hveqMid))
      (rw [hlrEq] at hnone) (cases hnone)
      (have hlrGt (< r1 lr))
      (rcases (Classical.em (= Nat lr r1)) with (or hlreq hlrne))
      (apply TM.absurd) (exact (hne (Eq.trans (Eq.symm (hveq hlreq)) (Eq.trans hveqMid (Eq.symm hmidv)))))
      (omega)
      (rcases (hsome lr hlrEq) with [_ [hstLt [_ hpolkaLr]]])
      (refine' (Exists.intro lr _))
      (refine' (And.intro _ (And.intro (hstLt (Or.inl hs)) _)))
      (omega)
      (rw [hepv]) (rw [hmidv]) (rw [(Eq.symm hveqMid)]) (exact hpolkaLr)
      (subst hmidNil) (exact (False.elim (TM.not_valid_nilVal hvmid)))
      ;; 3. UponProposalInProposeAndPrevote
      (rename_i p v vr mid hc hv hs hvr hprop hpolka hmid hround hstepP hstepO hdec hlv hlr hvv hvrF hmpr hpvIff hpc hevpr hepvIff hepc)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (have he1 (TM.EvPrevoteSubMsgs s)) (exact (And.left (And.right (And.right (And.right (And.right (And.right hinv)))))))
      (intro r q w h)
      (rcases (Iff.mp (hepvIff r q w) h) with (or ho [hrr [hww hmpv]]))
      (exact (Iff.mpr (hpvIff r q w) (Or.inl (he1 r q w ho))))
      (subst hrr) (subst hww) (exact (Iff.mpr (hpvIff r q w) (Or.inl hmpv)))
      (apply (TM.qntInv_prevote_step inst s s' p mid hinv hc hs hround hstepP hstepO hdec hlv hlr
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrevote s' r q w)] (Iff.mp (hpvIff r q w) h))
               hpc
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrevote s r q w)] (Iff.mpr (hepvIff r q w) (Or.inl h)))
               hepc hevPv' hnoNil'))
      (intro r1 v1 hv1 hvmid hne hlt hpc1)
      (rcases hmid with (or [[_ hlockCond] hmidv] [_ hmidNil]))
      (have hlockP (TM.LockInv inst s)) (exact (And.left (And.right (And.right hinv))))
      (rcases (hlockP p hc) with [_ [hsome hpcL]])
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hpc1))
      (rcases hlr1 with [hlrEq [hr1le [hveq _]]])
      (rcases hlockCond with (or hlrLe hveqMid))
      (have hlrVr (<= lr vr)) (exact (hlrLe lr hlrEq))
      (refine' (Exists.intro vr _))
      (refine' (And.intro _ (And.intro hvr _)))
      (omega)
      (rw [hmidv])
      (exact (TM.polka_mono (TM.State.msgsPrevote s) (TM.State.evPrevote s') vr v
               (fn [q :- TM.Proc, h :- (TM.State.msgsPrevote s vr q v)] (Iff.mpr (hepvIff vr q v) (Or.inr (And.intro (Eq.refl vr) (And.intro (Eq.refl v) h)))))
               hpolka))
      (have hlrGt (< r1 lr))
      (rcases (Classical.em (= Nat lr r1)) with (or hlreq hlrne))
      (apply TM.absurd) (exact (hne (Eq.trans (Eq.symm (hveq hlreq)) (Eq.trans hveqMid (Eq.symm hmidv)))))
      (omega)
      (rcases (hsome lr hlrEq) with [_ [hstLt [_ hpolkaLr]]])
      (refine' (Exists.intro lr _))
      (refine' (And.intro _ (And.intro (hstLt (Or.inl hs)) _)))
      (omega)
      (rw [hmidv]) (rw [(Eq.symm hveqMid)])
      (exact (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s p)
               (fn [x :- TM.Proc, h :- (TM.State.evPrevote s lr x (TM.State.lockedVal s p))] (Iff.mpr (hepvIff lr x (TM.State.lockedVal s p)) (Or.inl h)))
               hpolkaLr))
      (subst hmidNil) (exact (False.elim (TM.not_valid_nilVal hvmid)))
      ;; 4. UponQuorumOfPrevotesAny
      (rename_i p ev hc hs hevSub hq hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpcIff hevpr hepvIff hepc)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (have he1 (TM.EvPrevoteSubMsgs s)) (exact (And.left (And.right (And.right (And.right (And.right (And.right hinv)))))))
      (intro r q w h) (rw [hpv])
      (rcases (Iff.mp (hepvIff r q w) h) with (or ho [hrr hevw]))
      (exact (he1 r q w ho))
      (subst hrr) (exact (hevSub q w hevw))
      (exact (TM.qntInv_nil_precommit_step inst s s' p hinv hc hs hround hstepP hstepO hdec hlv hlr hpv
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrecommit s' r q w)] (Iff.mp (hpcIff r q w) h))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrecommit s r q w)] (Iff.mpr (hpcIff r q w) (Or.inl h)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrevote s r q w)] (Iff.mpr (hepvIff r q w) (Or.inl h)))
               hepc hevPv' hnoNil'))
      ;; 5a. UponProposalInPrevoteLock
      (rename_i p v vr hc hv hs hprop hpolka hround hstepP hstepO hdec hlvP hlvO hlrP hlrO hvvP hvvO hvrP hvrO hmpr hpv hpcIff hevpr hepvIff hepc)
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci [he1 _]]]]]])
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (intro r q w h) (rw [hpv])
      (rcases (Iff.mp (hepvIff r q w) h) with (or ho [hrr [hww hmpv]]))
      (exact (he1 r q w ho))
      (subst hrr) (subst hww) (exact hmpv)
      (have hpolkaEv' (TM.Polka (TM.State.evPrevote s') (TM.State.round s p) v))
      (exact (TM.polka_mono (TM.State.msgsPrevote s) (TM.State.evPrevote s') (TM.State.round s p) v
               (fn [q :- TM.Proc, h :- (TM.State.msgsPrevote s (TM.State.round s p) q v)]
                 (Iff.mpr (hepvIff (TM.State.round s p) q v) (Or.inr (And.intro (Eq.refl (TM.State.round s p)) (And.intro (Eq.refl v) h)))))
               hpolka))
      (have hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))))
      (intro r q w h) (exact (Iff.mpr (hepvIff r q w) (Or.inl h)))
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hevPv' hnoNil')))))))
      ;; NoFuture
      (intro q hcq) (rw [hround hpv])
      (refine' (And.intro _ (And.intro _ _)))
      (intro r w hgt)
      (refine' (And.intro (And.left ((And.left (hnf q hcq)) r w hgt)) _))
      (intro hpc') (rcases (Iff.mp (hpcIff r q w) hpc') with (or ho [hrr [hqeq _]]))
      (exact ((And.right ((And.left (hnf q hcq)) r w hgt)) ho))
      (subst hqeq) (omega)
      (intro w hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.propose)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (refine' (And.intro (And.left ((And.left (And.right (hnf q hcq))) w hstS)) _))
      (intro hpc') (rcases (Iff.mp (hpcIff (TM.State.round s q) q w) hpc') with (or ho [_ [hqeq _]]))
      (exact ((And.right ((And.left (And.right (hnf q hcq))) w hstS)) ho))
      (exact (hqp hqeq))
      (intro w hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.prevote)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (intro hpc') (rcases (Iff.mp (hpcIff (TM.State.round s q) q w) hpc') with (or ho [_ [hqeq _]]))
      (exact ((And.right (And.right (hnf q hcq))) w hstS ho))
      (exact (hqp hqeq))
      ;; NoCorrEquiv
      (intro q hcq) (rw [hpv])
      (refine' (And.intro (And.left (heq q hcq)) _))
      (intro r v1 v2 h1 h2)
      (rcases (Iff.mp (hpcIff r q v1) h1) with (or h1o [hr1 [hq1 hv1]]))
      (rcases (Iff.mp (hpcIff r q v2) h2) with (or h2o [hr2 [hq2 hv2]]))
      (exact ((And.right (heq q hcq)) r v1 v2 h1o h2o))
      (subst hq2) (subst hr2) (exact (False.elim ((And.right (And.right (hnf q hc))) v1 hs h1o)))
      (rcases (Iff.mp (hpcIff r q v2) h2) with (or h2o [_ [_ hv2]]))
      (subst hq1) (subst hr1) (exact (False.elim ((And.right (And.right (hnf q hc))) v2 hs h2o)))
      (rw [hv1 hv2])
      ;; LockInv
      (intro q hcq) (rw [hround])
      (by_cases hqp :- (= TM.Proc q p))
      ;; q = p
      (subst hqp) (rw [hlvP hlrP hstepP])
      (refine' (And.intro _ (And.intro _ _)))
      (intro hnone) (cases hnone)
      (intro lr hlrS) (cases hlrS)
      (refine' (And.intro (Nat.le_refl (TM.State.round s q)) (And.intro _ (And.intro hv hpolkaEv'))))
      (intro hst') (rcases hst' with (or h1 h2)) (cases h1) (cases h2)
      (intro r1 v1 hv1 hpc1)
      (rcases (Iff.mp (hpcIff r1 q v1) hpc1) with (or hold [hr1 [_ hv1eq]]))
      (obtain [lr0 hlr0] := ((And.right (And.right (hlock q hcq))) r1 v1 hv1 hold))
      (rcases hlr0 with [hlrEq0 [hr1le0 [_ hpolkaR1]]])
      (have hlrLt (< lr0 (TM.State.round s q)))
      (exact ((And.left (And.right ((And.left (And.right (hlock q hcq))) lr0 hlrEq0))) (Or.inr hs)))
      (refine' (Exists.intro (TM.State.round s q) _))
      (refine' (And.intro (Eq.refl (TM.ROpt.some (TM.State.round s q))) (And.intro _ (And.intro _ _))))
      (omega)
      (intro heqr) (omega)
      (exact (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [x :- TM.Proc] (hepvOld r1 x v1)) hpolkaR1))
      (subst hr1) (subst hv1eq)
      (refine' (Exists.intro (TM.State.round s q) _))
      (exact (And.intro (Eq.refl (TM.ROpt.some (TM.State.round s q))) (And.intro (Nat.le_refl (TM.State.round s q)) (And.intro (fn [_ :- (= Nat (TM.State.round s q) (TM.State.round s q))] (Eq.refl v1)) hpolkaEv'))))
      ;; q != p
      (rw [(hlvO q hqp) (hlrO q hqp) (hstepO q hqp)])
      (rcases (hlock q hcq) with [hnone [hsome hpcL]])
      (refine' (And.intro hnone (And.intro _ _)))
      (intro lr hlrS)
      (rcases (hsome lr hlrS) with [hle [hst [hv0 hpolka0]]])
      (exact (And.intro hle (And.intro hst (And.intro hv0 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s q) (fn [x :- TM.Proc] (hepvOld lr x (TM.State.lockedVal s q))) hpolka0)))))
      (intro r1 v1 hv1 hpc1)
      (rcases (Iff.mp (hpcIff r1 q v1) hpc1) with (or hold [_ [hqeq _]]))
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hold))
      (rcases hlr1 with [hlrEq [hrle [hveq hpolkaR1]]])
      (refine' (Exists.intro lr _))
      (exact (And.intro hlrEq (And.intro hrle (And.intro hveq (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [x :- TM.Proc] (hepvOld r1 x v1)) hpolkaR1)))))
      (exact (False.elim (hqp hqeq)))
      ;; LockHistory
      (intro q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2)
      (rw [hpv] at hpv2)
      (rcases (Iff.mp (hpcIff r1 q v1) hpc1) with (or hold [hr1 [hqeq _]]))
      (obtain [r hr] := (hhist q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hold hpv2))
      (rcases hr with [h1 [h2 hpolkaR]])
      (refine' (Exists.intro r _))
      (exact (And.intro h1 (And.intro h2 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r v2 (fn [x :- TM.Proc] (hepvOld r x v2)) hpolkaR))))
      (subst hqeq) (subst hr1)
      (exact (False.elim ((And.left ((And.left (hnf q hc)) r2 v2 hlt)) hpv2)))
      ;; DecisionInvReal
      (intro q hcq hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci q hcq hne) with [hv0 hex])
      (obtain [r0 hr0] := hex)
      (refine' (And.intro hv0 _))
      (refine' (Exists.intro r0 _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.RealEvPrecommit s') r0 (TM.State.decision s q)
               (fn [x :- TM.Proc, h :- (TM.RealEvPrecommit s r0 x (TM.State.decision s q))]
                 (And.intro (Iff.mpr (hpcIff r0 x (TM.State.decision s q)) (Or.inl (And.left h)))
                            (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc r0 x (TM.State.decision s q) (And.right h))))
               hr0))
      ;; 5b. UponProposalInCommitValid
      (rename_i p v vr hc hv hs hprop hpolka hround hstep hdec hlv hlr hvvP hvvO hvrP hvrO hmpr hpv hpc hevpr hepvIff hepc)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (have he1 (TM.EvPrevoteSubMsgs s)) (exact (And.left (And.right (And.right (And.right (And.right (And.right hinv)))))))
      (intro r q w h) (rw [hpv])
      (rcases (Iff.mp (hepvIff r q w) h) with (or ho [hrr [hww hmpv]]))
      (exact (he1 r q w ho))
      (subst hrr) (subst hww) (exact hmpv)
      (exact (TM.qntInv_ev_mono inst s s' hinv hround hstep hdec hlv hlr hpv hpc
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrevote s r q w)] (Iff.mpr (hepvIff r q w) (Or.inl h)))
               (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc)
               hevPv' hnoNil'))
      ;; 6. UponQuorumOfPrecommitsAny
      (rename_i p ev hc hnd hevSub hq hroundP hroundO hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepcIff)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (intro r q w h) (rw [hpv]) (rw [hepv] at h)
      (exact ((And.left (And.right (And.right (And.right (And.right (And.right hinv)))))) r q w h))
      (have hlt (< (TM.State.round s p) (+ (TM.State.round s p) 1))) (omega)
      (exact (TM.qntInv_advance_round_step inst s s' p (+ (TM.State.round s p) 1) hinv hc hlt hroundP hroundO hstepP hstepO hdec hlv hlr hpv hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrecommit s r q w)] (Iff.mpr (hepcIff r q w) (Or.inl h)))
               hevPv' hnoNil'))
      ;; 7. UponProposalInPrecommitNoDecision
      (rename_i p v r vr hc hv hnd hprop hquorum hround hstepP hstepO hdecP hdecO hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepcIff)
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci [he1 _]]]]]])
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (intro r0 q w h) (rw [hpv]) (rw [hepv] at h) (exact (he1 r0 q w h))
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro hevPv' hnoNil')))))))
      ;; NoFuture
      (intro q hcq) (rw [hround hpv hpc])
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP])
      (refine' (And.intro (And.left (hnf q hcq)) (And.intro _ _)))
      (intro w hst) (cases hst)
      (intro w hst) (cases hst)
      (rw [(hstepO q hqp)]) (exact (hnf q hcq))
      ;; NoCorrEquiv
      (intro q hcq) (rw [hpv hpc]) (exact (heq q hcq))
      ;; LockInv
      (intro q hcq) (rw [hround hlv hlr hpc hepv])
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP])
      (rcases (hlock q hcq) with [hnone [hsome hpcL]])
      (refine' (And.intro hnone (And.intro _ hpcL)))
      (intro lr hlrS)
      (rcases (hsome lr hlrS) with [hle [_ [hv0 hpolka0]]])
      (refine' (And.intro hle (And.intro _ (And.intro hv0 hpolka0))))
      (intro hst') (rcases hst' with (or h1 h2)) (cases h1) (cases h2)
      (rw [(hstepO q hqp)]) (exact (hlock q hcq))
      ;; LockHistory
      (intro q hcq) (rw [hpv hpc hepv]) (exact (hhist q hcq))
      ;; DecisionInvReal
      (intro q hcq hne)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hdecP])
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.State.msgsPrecommit s) (TM.RealEvPrecommit s') r v
               (fn [q0 :- TM.Proc, h :- (TM.State.msgsPrecommit s r q0 v)]
                 (And.intro (TM.map_eq_imp (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s) hpc r q0 v h)
                            (Iff.mpr (hepcIff r q0 v) (Or.inr (And.intro (Eq.refl r) (And.intro (Eq.refl v) h))))))
               hquorum))
      (rw [(hdecO q hqp)]) (rw [(hdecO q hqp)] at hne)
      (rcases (hdeci q hcq hne) with [hv0 hex])
      (obtain [r0 hr0] := hex)
      (refine' (And.intro hv0 _))
      (refine' (Exists.intro r0 _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.RealEvPrecommit s') r0 (TM.State.decision s q)
               (fn [x :- TM.Proc, h :- (TM.RealEvPrecommit s r0 x (TM.State.decision s q))]
                 (And.intro (TM.map_eq_imp (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s) hpc r0 x (TM.State.decision s q) (And.left h))
                            (Iff.mpr (hepcIff r0 x (TM.State.decision s q)) (Or.inl (And.right h)))))
               hr0))
      ;; 8. OnTimeoutPropose
      (rename_i p hc hs hnp hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpvIff hpc hevpr hepv hepc)
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (intro r q w h) (rw [hepv] at h)
      (exact (Iff.mpr (hpvIff r q w) (Or.inl ((And.left (And.right (And.right (And.right (And.right (And.right hinv)))))) r q w h))))
      (apply (TM.qntInv_prevote_step inst s s' p TM.Val.nilVal hinv hc hs hround hstepP hstepO hdec hlv hlr
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrevote s' r q w)] (Iff.mp (hpvIff r q w) h))
               hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               hepc hevPv' hnoNil'))
      (intro r1 v1 _ hvnil _ _ _) (exact (False.elim (TM.not_valid_nilVal hvnil)))
      ;; 9. OnQuorumOfNilPrevotes (either tlaEvidence = true, OR corr = n4f2Corr where nil quorum is impossible!)
      (rename_i p hc hs hpolka hround hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpcIff hevpr hepv hepc)
      (rcases hmode with (or htla hcorr))
      (have hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))))
      (intro r q w h) (have hiff (Iff (TM.State.evPrevote s' r q w) (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal))) (TM.State.evPrevote s r q w))))
      (have h0 (Iff (TM.State.evPrevote s' r q w) (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal))) (match (TM.Inst.tlaEvidence inst) Bool.true (TM.State.evPrevote s r q w) Bool.false (TM.State.evPrecommit s r q w)))))
      (exact (hepv r q w)) (rw [htla] at h0) (exact h0)
      (exact (Iff.mpr hiff (Or.inr h)))
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (have he1 (TM.EvPrevoteSubMsgs s)) (exact (And.left (And.right (And.right (And.right (And.right (And.right hinv)))))))
      (intro r q w h) (rw [hpv])
      (have h0 (Iff (TM.State.evPrevote s' r q w) (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal))) (match (TM.Inst.tlaEvidence inst) Bool.true (TM.State.evPrevote s r q w) Bool.false (TM.State.evPrecommit s r q w)))))
      (exact (hepv r q w)) (rw [htla] at h0)
      (rcases (Iff.mp h0 h) with (or [hrr [hww hmpv]] ho))
      (subst hrr) (subst hww) (exact hmpv)
      (exact (he1 r q w ho))
      (exact (TM.qntInv_nil_precommit_step inst s s' p hinv hc hs hround hstepP hstepO hdec hlv hlr hpv
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrecommit s' r q w)] (Iff.mp (hpcIff r q w) h))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.msgsPrecommit s r q w)] (Iff.mpr (hpcIff r q w) (Or.inl h)))
               hepvOld hepc hevPv' hnoNil'))
      (exact (False.elim (TM.n4f2_noFaultyNilPrevote_implies_noNilQuorum inst s hcorr
                           (And.right (And.right (And.right (And.right (And.right (And.right hinv))))))
                           (TM.State.round s p) hpolka)))
      ;; 10. OnRoundCatchup (works for BOTH tlaEvidence = true AND tlaEvidence = false!)
      (rename_i p r' evPr evPv evPc hc hnd hgt hevPrSub hevPvSub hevPcSub ht1 hroundP hroundO hstepP hstepO hdec hlv hlr hvv hvr hmpr hpv hpc hevpr hepv hepc)
      (have hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))))
      (intro r q w h) (exact (Iff.mpr (hepv r q w) (Or.inl h)))
      (have hepcOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrecommit s r q w) (TM.State.evPrecommit s' r q w))))
      (intro r q w h) (exact (Iff.mpr (hepc r q w) (Or.inl h)))
      (have hevPv' (TM.EvPrevoteSubMsgs s'))
      (have he1 (TM.EvPrevoteSubMsgs s)) (exact (And.left (And.right (And.right (And.right (And.right (And.right hinv)))))))
      (intro r q w h) (rw [hpv])
      (rcases (Iff.mp (hepv r q w) h) with (or ho [hrr hevw]))
      (exact (he1 r q w ho))
      (subst hrr) (exact (hevPvSub q w hevw))
      (exact (TM.qntInv_advance_round_step inst s s' p r' hinv hc hgt hroundP hroundO hstepP hstepO hdec hlv hlr hpv hpc hepvOld hepcOld hevPv' hnoNil')))

    (a/theorem TM.qntInv_inductive
      [inst :- TM.Inst,
       hmode :- (Or (= Bool (TM.Inst.tlaEvidence inst) Bool.true)
                    (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr))]
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst) (fn [_ :- Unit, s :- TM.State] (TM.QntInv inst s)))
      (exact (Writ.RTS.invariant_of_inductive Unit TM.State Unit (TM.rts inst)
               (fn [_ :- Unit, s :- TM.State] (TM.QntInv inst s))
               (fn [_ :- Unit, s :- TM.State, _ :- True, hinit :- (TM.Init inst s)] (TM.qntInv_init inst s hinit))
               (fn [_ :- Unit, s :- TM.State, _ :- Unit, s' :- TM.State, _ :- True, hinv :- (TM.QntInv inst s), htr :- (TM.StepRel inst s s')]
                 (TM.qntInv_step inst hmode s s' hinv htr)))))

    ;; Inductive invariant theorem over Writ.RTS for .qnt n4_f2 (tlaEvidence = false!)
    (a/theorem TM.n4f2_qnt_qntInv_inductive []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                          (fn [_ :- Unit, s :- TM.State] (TM.QntInv TM.n4f2QntBug s)))
      (exact (TM.qntInv_inductive TM.n4f2QntBug (Or.inr (Eq.refl TM.n4f2Corr)))))

    ;; Inductive invariant theorem over Writ.RTS for any TLA+ instance (exact TypedInv)
    (a/theorem TM.typedInv_inductive
      [inst :- TM.Inst, htla :- (= Bool (TM.Inst.tlaEvidence inst) Bool.true)]
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst) (fn [_ :- Unit, s :- TM.State] (TM.TypedInv inst s)))
      (intro c s hr)
      (have hq (TM.QntInv inst s))
      (exact (TM.qntInv_inductive inst (Or.inl htla) c s hr))
      (have hepc (TM.EvPrecommitSubMsgs s))
      (exact (TM.evPrecommitSubMsgs_inductive inst htla c s hr))
      (rcases hq with [hnf [heq [hlock [hhist [hdec [hepv _]]]]]])
      (refine' (And.intro hnf (And.intro heq (And.intro hlock (And.intro hhist (And.intro _ (And.intro hepv hepc)))))))
      (intro p hc hne)
      (rcases (hdec p hc hne) with [hv hex])
      (obtain [r hrp] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.RealEvPrecommit s) (TM.State.evPrecommit s) r (TM.State.decision s p)
               (fn [q :- TM.Proc, h :- (TM.RealEvPrecommit s r q (TM.State.decision s p))] (And.right h)) hrp)))

    ;; ── TOP-LEVEL KERNEL THEOREMS ───────────────────────────────────────────────────────

    ;; 1. Unbounded-round n4_f1 Agreement (TLA+)
    (a/theorem TM.n4f1_agreement []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1) (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f1)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f1 s))
               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1 s))
               (TM.typedInv_inductive TM.n4f1 (Eq.refl Bool.true))
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.TypedInv TM.n4f1 s)] (TM.typedInv_implies_n4f1_agreement s hinv)))))

    ;; 2. Unbounded-round n4_f1 Validity (TLA+)
    (a/theorem TM.n4f1_validity []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1) (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f1)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f1 s))
               (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1 s))
               (TM.typedInv_inductive TM.n4f1 (Eq.refl Bool.true))
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.TypedInv TM.n4f1 s)] (TM.typedInv_implies_validity TM.n4f1 s hinv)))))

    ;; 3. Unbounded-round n4_f2 Accountability (TLA+, full evidence state + arbitrary subset draws)
    (a/theorem TM.n4f2_accountability []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla) (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f2Tla)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f2Tla s))
               (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s))
               (TM.typedInv_inductive TM.n4f2Tla (Eq.refl Bool.true))
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.TypedInv TM.n4f2Tla s)] (TM.typedInv_implies_n4f2_accountability s hinv)))))

    ;; 4. Unbounded-round n4_f2 Accountability for the .qnt (tlaEvidence = false!)
    ;; Closes writ#221 / writ-c7d.151: OnQuorumOfNilPrevotes is unreachable at n4_f2, and
    ;; OnRoundCatchup preserves evPrevote <= msgsPrevote and monotonicity of RealEvPrecommit.
    (a/theorem TM.n4f2_qnt_accountability []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug) (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f2QntBug)
               (fn [_ :- Unit, s :- TM.State] (TM.QntInv TM.n4f2QntBug s))
               (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s))
               TM.n4f2_qnt_qntInv_inductive
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.QntInv TM.n4f2QntBug s)]
                 (TM.qntInv_implies_n4f2_accountability TM.n4f2QntBug (Eq.refl TM.n4f2Corr) s hinv)))))])

;; ── Constructive core-state simulation between TLA+ and .qnt evidence variants ───────────

(def ^:private sim-forms
  '[;; Agreement/Validity and all StepRel guards depend only on the 10 non-evidence fields.
    (a/defn TM.SameCore [s1 :- TM.State, s2 :- TM.State] Prop
      (And (= (=> TM.Proc Nat) (TM.State.round s1) (TM.State.round s2))
           (And (= (=> TM.Proc TM.Step) (TM.State.step s1) (TM.State.step s2))
                (And (= (=> TM.Proc TM.Val) (TM.State.decision s1) (TM.State.decision s2))
                     (And (= (=> TM.Proc TM.Val) (TM.State.lockedVal s1) (TM.State.lockedVal s2))
                          (And (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s1) (TM.State.lockedRound s2))
                               (And (= (=> TM.Proc TM.Val) (TM.State.validVal s1) (TM.State.validVal s2))
                                    (And (= (=> TM.Proc TM.ROpt) (TM.State.validRound s1) (TM.State.validRound s2))
                                         (And (= (=> Nat TM.Proc TM.Val TM.ROpt Prop) (TM.State.msgsPropose s1) (TM.State.msgsPropose s2))
                                              (And (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s1) (TM.State.msgsPrevote s2))
                                                   (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s1) (TM.State.msgsPrecommit s2))))))))))))

    (a/defn TM.withEv
      [core :- TM.State,
       evPr :- (=> Nat TM.Proc TM.Val TM.ROpt Prop),
       evPv :- (=> Nat TM.Proc TM.Val Prop),
       evPc :- (=> Nat TM.Proc TM.Val Prop)] TM.State
      (TM.State.mk
        (TM.State.round core) (TM.State.step core) (TM.State.decision core)
        (TM.State.lockedVal core) (TM.State.lockedRound core)
        (TM.State.validVal core) (TM.State.validRound core)
        (TM.State.msgsPropose core) (TM.State.msgsPrevote core) (TM.State.msgsPrecommit core)
        evPr evPv evPc))

    (a/theorem TM.sameCore_refl [s :- TM.State] (TM.SameCore s s)
      (exact (And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _)
               (And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _)
                 (And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _) (Eq.refl _))))))))))))

    (a/theorem TM.sameCore_withEv
      [core :- TM.State,
       evPr :- (=> Nat TM.Proc TM.Val TM.ROpt Prop),
       evPv :- (=> Nat TM.Proc TM.Val Prop),
       evPc :- (=> Nat TM.Proc TM.Val Prop)]
      (TM.SameCore core (TM.withEv core evPr evPv evPc))
      (exact (And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _)
               (And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _)
                 (And.intro (Eq.refl _) (And.intro (Eq.refl _) (And.intro (Eq.refl _) (Eq.refl _))))))))))))

    (a/theorem TM.other_eq_of_eq
      [A :- Type, f1 :- (=> TM.Proc A), f2 :- (=> TM.Proc A), g :- (=> TM.Proc A), p :- TM.Proc,
       hfg :- (= (=> TM.Proc A) f1 f2),
       ho :- (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= A (g q) (f1 q))))]
      (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= A (g q) (f2 q))))
      (intro q hnq) (rw [(Eq.symm hfg)]) (exact (ho q hnq)))

    (a/theorem TM.mid_of_iff
      [P :- Prop, Q :- Prop, mid :- TM.Val, v :- TM.Val,
       hiff :- (Iff P Q),
       h :- (Or (And P (= TM.Val mid v)) (And (Not P) (= TM.Val mid TM.Val.nilVal)))]
      (Or (And Q (= TM.Val mid v)) (And (Not Q) (= TM.Val mid TM.Val.nilVal)))
      (rcases h with (or [hp heq] [hnp heq]))
      (exact (Or.inl (And.intro (Iff.mp hiff hp) heq)))
      (exact (Or.inr (And.intro (fn [hq :- Q] (hnp (Iff.mpr hiff hq))) heq))))

    ;; Transparent state constructors pairing s1''s core fields with s2's inst2-updated evidence
    (a/defn TM.simNoEv [s1' :- TM.State, s2 :- TM.State] TM.State
      (TM.withEv s1' (TM.State.evPropose s2) (TM.State.evPrevote s2) (TM.State.evPrecommit s2)))

    (a/defn TM.simPropose [inst2 :- TM.Inst, s1' :- TM.State, s2 :- TM.State, p :- TM.Proc, v :- TM.Val] TM.State
      (TM.withEv s1'
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
          (Or (TM.State.evPropose s2 r q w vr)
              (And (= Nat r (TM.State.round s2 p))
                   (And (= TM.Proc q (TM.Inst.proposer inst2 (TM.State.round s2 p)))
                        (And (= TM.Val w v) (= TM.ROpt vr TM.ROpt.none))))))
        (TM.State.evPrevote s2) (TM.State.evPrecommit s2)))

    (a/defn TM.simProposeVR [inst2 :- TM.Inst, s1' :- TM.State, s2 :- TM.State, p :- TM.Proc, v :- TM.Val, vr :- Nat] TM.State
      (TM.withEv s1'
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
          (Or (TM.State.evPropose s2 r q w vr0)
              (And (= Nat r (TM.State.round s2 p))
                   (And (= TM.Proc q (TM.Inst.proposer inst2 (TM.State.round s2 p)))
                        (And (= TM.Val w v) (= TM.ROpt vr0 (TM.ROpt.some vr)))))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s2 r q w)
              (And (= Nat r vr) (And (= TM.Val w v) (TM.State.msgsPrevote s2 vr q v)))))
        (TM.State.evPrecommit s2)))

    (a/defn TM.simPvAny [s1' :- TM.State, s2 :- TM.State, p :- TM.Proc, ev :- (=> TM.Proc TM.Val Prop)] TM.State
      (TM.withEv s1' (TM.State.evPropose s2)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s2 r q w) (And (= Nat r (TM.State.round s2 p)) (ev q w))))
        (TM.State.evPrecommit s2)))

    (a/defn TM.simPvLock [inst2 :- TM.Inst, s1' :- TM.State, s2 :- TM.State, p :- TM.Proc, v :- TM.Val, vr :- TM.ROpt] TM.State
      (TM.withEv s1'
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
          (Or (TM.State.evPropose s2 r q w vr0)
              (And (= Nat r (TM.State.round s2 p))
                   (And (= TM.Proc q (TM.Inst.proposer inst2 (TM.State.round s2 p)))
                        (And (= TM.Val w v) (= TM.ROpt vr0 vr))))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s2 r q w)
              (And (= Nat r (TM.State.round s2 p)) (And (= TM.Val w v) (TM.State.msgsPrevote s2 (TM.State.round s2 p) q v)))))
        (TM.State.evPrecommit s2)))

    (a/defn TM.simPcAny [s1' :- TM.State, s2 :- TM.State, p :- TM.Proc, ev :- (=> TM.Proc TM.Val Prop)] TM.State
      (TM.withEv s1' (TM.State.evPropose s2) (TM.State.evPrevote s2)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrecommit s2 r q w) (And (= Nat r (TM.State.round s2 p)) (ev q w))))))

    (a/defn TM.simDecide [inst2 :- TM.Inst, s1' :- TM.State, s2 :- TM.State, v :- TM.Val, r :- Nat, vr :- TM.ROpt] TM.State
      (TM.withEv s1'
        (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
          (Or (TM.State.evPropose s2 r0 q w vr0)
              (And (= Nat r0 r)
                   (And (= TM.Proc q (TM.Inst.proposer inst2 r))
                        (And (= TM.Val w v) (= TM.ROpt vr0 vr))))))
        (TM.State.evPrevote s2)
        (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrecommit s2 r0 q w)
              (And (= Nat r0 r) (And (= TM.Val w v) (TM.State.msgsPrecommit s2 r q v)))))))

    (a/defn TM.simNilPv [inst2 :- TM.Inst, s1' :- TM.State, s2 :- TM.State, p :- TM.Proc] TM.State
      (TM.withEv s1' (TM.State.evPropose s2)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (And (= Nat r (TM.State.round s2 p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s2 (TM.State.round s2 p) q TM.Val.nilVal)))
              (match (TM.Inst.tlaEvidence inst2)
                Bool.true (TM.State.evPrevote s2 r q w)
                Bool.false (TM.State.evPrecommit s2 r q w))))
        (TM.State.evPrecommit s2)))

    (a/defn TM.simCatchup
      [inst2 :- TM.Inst, s1' :- TM.State, s2 :- TM.State, r' :- Nat,
       evPr :- (=> TM.Proc TM.Val TM.ROpt Prop),
       evPv :- (=> TM.Proc TM.Val Prop),
       evPc :- (=> TM.Proc TM.Val Prop)] TM.State
      (TM.withEv s1'
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
          (Or (TM.State.evPropose s2 r q w vr) (And (= Nat r r') (evPr q w vr))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s2 r q w) (And (= Nat r r') (evPv q w))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrecommit s2 r q w)
              (And (= Nat r r')
                   (match (TM.Inst.tlaEvidence inst2)
                     Bool.true (evPc q w)
                     Bool.false (evPv q w)))))))

    ;; Constructive (0-axiom) lockstep simulation of core state across tlaEvidence variants
    (a/theorem TM.step_sim_core
      [inst1 :- TM.Inst, inst2 :- TM.Inst,
       hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst1) (TM.Inst.corr inst2)),
       hprop :- (= (=> Nat TM.Proc) (TM.Inst.proposer inst1) (TM.Inst.proposer inst2)),
       s1 :- TM.State, s1' :- TM.State, s2 :- TM.State,
       hsame :- (TM.SameCore s1 s2),
       htr :- (TM.StepRel inst1 s1 s1')]
      (Exists (fn [s2' :- TM.State] (And (TM.StepRel inst2 s2 s2') (TM.SameCore s1' s2'))))
      (rcases hsame with [hrd [hst [hdc [hlv [hlr [hvv [hvr [hmpr [hmpv hmpc]]]]]]]]])
      (cases htr)
      ;; 1. InsertProposal
      (rename_i p v hc hv hs hp hnoDup hround hstep hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.propose)) (rw [(Eq.symm hst)]) (exact hs)
      (have hp2 (= TM.Proc (TM.Inst.proposer inst2 (TM.State.round s2 p)) p)) (rw [(Eq.symm hprop) (Eq.symm hrd)]) (exact hp)
      (have hnoDup2 (forall [w :- TM.Val, vr :- TM.ROpt] (Not (TM.State.msgsPropose s2 (TM.State.round s2 p) p w vr))))
      (intro w vr) (rw [(Eq.symm hmpr) (Eq.symm hrd)]) (exact (hnoDup w vr))
      (have hmpr2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                    (Iff (TM.State.msgsPropose s1' r q w vr)
                         (Or (TM.State.msgsPropose s2 r q w vr)
                             (And (= Nat r (TM.State.round s2 p))
                                  (And (= TM.Proc q p)
                                       (And (= TM.Val w (TM.proposalVal (TM.State.validVal s2 p) v))
                                            (= TM.ROpt vr (TM.State.validRound s2 p)))))))))
      (intro r q w vr) (rw [(Eq.symm hmpr) (Eq.symm hrd) (Eq.symm hvv) (Eq.symm hvr)]) (exact (hmpr' r q w vr))
      (refine' (Exists.intro (TM.simNoEv s1' s2) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' (TM.State.evPropose s2) (TM.State.evPrevote s2) (TM.State.evPrecommit s2))))
      (exact (TM.StepRel.insertProposal s2 (TM.simNoEv s1' s2)
               p v hc2 hv hs2 hp2 hnoDup2
               (Eq.trans hround hrd) (Eq.trans hstep hst) (Eq.trans hdec hdc)
               (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               hmpr2 (Eq.trans hpv' hmpv) (Eq.trans hpc' hmpc) (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      ;; 2. UponProposalInPropose
      (rename_i p v mid hc hv hs hpr hmid hround hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.propose)) (rw [(Eq.symm hst)]) (exact hs)
      (have hpr2 (TM.State.msgsPropose s2 (TM.State.round s2 p) (TM.Inst.proposer inst2 (TM.State.round s2 p)) v TM.ROpt.none))
      (rw [(Eq.symm hmpr) (Eq.symm hprop) (Eq.symm hrd)]) (exact hpr)
      (have hcanIff (Iff (TM.CanPrevotePropose s1 p v) (TM.CanPrevotePropose s2 p v)))
      (unfold TM.CanPrevotePropose) (rw [hlr hlv]) (exact (TM.iff_refl _))
      (have hmid2 (Or (And (TM.CanPrevotePropose s2 p v) (= TM.Val mid v)) (And (Not (TM.CanPrevotePropose s2 p v)) (= TM.Val mid TM.Val.nilVal))))
      (exact (TM.mid_of_iff (TM.CanPrevotePropose s1 p v) (TM.CanPrevotePropose s2 p v) mid v hcanIff hmid))
      (have hpv2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (Iff (TM.State.msgsPrevote s1' r q w)
                        (Or (TM.State.msgsPrevote s2 r q w)
                            (And (= Nat r (TM.State.round s2 p)) (And (= TM.Proc q p) (= TM.Val w mid)))))))
      (intro r q w) (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact (hpv' r q w))
      (refine' (Exists.intro (TM.simPropose inst2 s1' s2 p v) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponProposalInPropose s2 (TM.simPropose inst2 s1' s2 p v) p v mid hc2 hv hs2 hpr2 hmid2
               (Eq.trans hround hrd) hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) hpv2 (Eq.trans hpc' hmpc)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.simPropose inst2 s1' s2 p v) r q w vr)))
               (Eq.refl _) (Eq.refl _)))
      ;; 3. UponProposalInProposeAndPrevote
      (rename_i p v vr mid hc hv hs hvrLt hpr hpolka hmid hround hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.propose)) (rw [(Eq.symm hst)]) (exact hs)
      (have hvrLt2 (< vr (TM.State.round s2 p))) (rw [(Eq.symm hrd)]) (exact hvrLt)
      (have hpr2 (TM.State.msgsPropose s2 (TM.State.round s2 p) (TM.Inst.proposer inst2 (TM.State.round s2 p)) v (TM.ROpt.some vr)))
      (rw [(Eq.symm hmpr) (Eq.symm hprop) (Eq.symm hrd)]) (exact hpr)
      (have hpolka2 (TM.Polka (TM.State.msgsPrevote s2) vr v)) (rw [(Eq.symm hmpv)]) (exact hpolka)
      (have hcanIff (Iff (TM.CanPrevoteVR s1 p v vr) (TM.CanPrevoteVR s2 p v vr)))
      (unfold TM.CanPrevoteVR) (rw [hlr hlv]) (exact (TM.iff_refl _))
      (have hmid2 (Or (And (TM.CanPrevoteVR s2 p v vr) (= TM.Val mid v)) (And (Not (TM.CanPrevoteVR s2 p v vr)) (= TM.Val mid TM.Val.nilVal))))
      (exact (TM.mid_of_iff (TM.CanPrevoteVR s1 p v vr) (TM.CanPrevoteVR s2 p v vr) mid v hcanIff hmid))
      (have hpv2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (Iff (TM.State.msgsPrevote s1' r q w)
                        (Or (TM.State.msgsPrevote s2 r q w)
                            (And (= Nat r (TM.State.round s2 p)) (And (= TM.Proc q p) (= TM.Val w mid)))))))
      (intro r q w) (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact (hpv' r q w))
      (refine' (Exists.intro (TM.simProposeVR inst2 s1' s2 p v vr) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponProposalInProposeAndPrevote s2 (TM.simProposeVR inst2 s1' s2 p v vr) p v vr mid hc2 hv hs2 hvrLt2 hpr2 hpolka2 hmid2
               (Eq.trans hround hrd) hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) hpv2 (Eq.trans hpc' hmpc)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.simProposeVR inst2 s1' s2 p v vr) r q w vr0)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.simProposeVR inst2 s1' s2 p v vr) r q w)))
               (Eq.refl _)))
      ;; 4. UponQuorumOfPrevotesAny
      (rename_i p ev hc hs hevSub hq hround hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.prevote)) (rw [(Eq.symm hst)]) (exact hs)
      (have hevSub2 (forall [q :- TM.Proc, w :- TM.Val] (=> (ev q w) (TM.State.msgsPrevote s2 (TM.State.round s2 p) q w))))
      (intro q w) (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact (hevSub q w))
      (have hpc2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (Iff (TM.State.msgsPrecommit s1' r q w)
                        (Or (TM.State.msgsPrecommit s2 r q w)
                            (And (= Nat r (TM.State.round s2 p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))))
      (intro r q w) (rw [(Eq.symm hmpc) (Eq.symm hrd)]) (exact (hpc' r q w))
      (refine' (Exists.intro (TM.simPvAny s1' s2 p ev) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponQuorumOfPrevotesAny s2 (TM.simPvAny s1' s2 p ev) p ev hc2 hs2 hevSub2 hq
               (Eq.trans hround hrd) hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) hpc2 (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.simPvAny s1' s2 p ev) r q w)))
               (Eq.refl _)))
      ;; 5a. UponProposalInPrevoteLock
      (rename_i p v vr hc hv hs hpr hpolka hround hstepP hstepO hdec hlvP hlvO hlrP hlrO hvvP hvvO hvrP hvrO hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.prevote)) (rw [(Eq.symm hst)]) (exact hs)
      (have hpr2 (TM.State.msgsPropose s2 (TM.State.round s2 p) (TM.Inst.proposer inst2 (TM.State.round s2 p)) v vr))
      (rw [(Eq.symm hmpr) (Eq.symm hprop) (Eq.symm hrd)]) (exact hpr)
      (have hpolka2 (TM.Polka (TM.State.msgsPrevote s2) (TM.State.round s2 p) v))
      (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact hpolka)
      (have hlrP2 (= TM.ROpt (TM.State.lockedRound s1' p) (TM.ROpt.some (TM.State.round s2 p)))) (rw [(Eq.symm hrd)]) (exact hlrP)
      (have hvrP2 (= TM.ROpt (TM.State.validRound s1' p) (TM.ROpt.some (TM.State.round s2 p)))) (rw [(Eq.symm hrd)]) (exact hvrP)
      (have hpc2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (Iff (TM.State.msgsPrecommit s1' r q w)
                        (Or (TM.State.msgsPrecommit s2 r q w)
                            (And (= Nat r (TM.State.round s2 p)) (And (= TM.Proc q p) (= TM.Val w v)))))))
      (intro r q w) (rw [(Eq.symm hmpc) (Eq.symm hrd)]) (exact (hpc' r q w))
      (refine' (Exists.intro (TM.simPvLock inst2 s1' s2 p v vr) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponProposalInPrevoteLock s2 (TM.simPvLock inst2 s1' s2 p v vr) p v vr hc2 hv hs2 hpr2 hpolka2
               (Eq.trans hround hrd) hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc)
               hlvP (TM.other_eq_of_eq TM.Val (TM.State.lockedVal s1) (TM.State.lockedVal s2) (TM.State.lockedVal s1') p hlv hlvO)
               hlrP2 (TM.other_eq_of_eq TM.ROpt (TM.State.lockedRound s1) (TM.State.lockedRound s2) (TM.State.lockedRound s1') p hlr hlrO)
               hvvP (TM.other_eq_of_eq TM.Val (TM.State.validVal s1) (TM.State.validVal s2) (TM.State.validVal s1') p hvv hvvO)
               hvrP2 (TM.other_eq_of_eq TM.ROpt (TM.State.validRound s1) (TM.State.validRound s2) (TM.State.validRound s1') p hvr hvrO)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) hpc2
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.simPvLock inst2 s1' s2 p v vr) r q w vr0)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.simPvLock inst2 s1' s2 p v vr) r q w)))
               (Eq.refl _)))
      ;; 5b. UponProposalInCommitValid
      (rename_i p v vr hc hv hs hpr hpolka hround hstep hdec hlv' hlr' hvvP hvvO hvrP hvrO hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.precommit)) (rw [(Eq.symm hst)]) (exact hs)
      (have hpr2 (TM.State.msgsPropose s2 (TM.State.round s2 p) (TM.Inst.proposer inst2 (TM.State.round s2 p)) v vr))
      (rw [(Eq.symm hmpr) (Eq.symm hprop) (Eq.symm hrd)]) (exact hpr)
      (have hpolka2 (TM.Polka (TM.State.msgsPrevote s2) (TM.State.round s2 p) v))
      (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact hpolka)
      (have hvrP2 (= TM.ROpt (TM.State.validRound s1' p) (TM.ROpt.some (TM.State.round s2 p)))) (rw [(Eq.symm hrd)]) (exact hvrP)
      (refine' (Exists.intro (TM.simPvLock inst2 s1' s2 p v vr) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponProposalInCommitValid s2 (TM.simPvLock inst2 s1' s2 p v vr) p v vr hc2 hv hs2 hpr2 hpolka2
               (Eq.trans hround hrd) (Eq.trans hstep hst) (Eq.trans hdec hdc)
               (Eq.trans hlv' hlv) (Eq.trans hlr' hlr)
               hvvP (TM.other_eq_of_eq TM.Val (TM.State.validVal s1) (TM.State.validVal s2) (TM.State.validVal s1') p hvv hvvO)
               hvrP2 (TM.other_eq_of_eq TM.ROpt (TM.State.validRound s1) (TM.State.validRound s2) (TM.State.validRound s1') p hvr hvrO)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) (Eq.trans hpc' hmpc)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.simPvLock inst2 s1' s2 p v vr) r q w vr0)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.simPvLock inst2 s1' s2 p v vr) r q w)))
               (Eq.refl _)))
      ;; 6. UponQuorumOfPrecommitsAny
      (rename_i p ev hc hnd hevSub hq hroundP hroundO hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hnd2 (Not (= TM.Step (TM.State.step s2 p) TM.Step.decided))) (rw [(Eq.symm hst)]) (exact hnd)
      (have hevSub2 (forall [q :- TM.Proc, w :- TM.Val] (=> (ev q w) (TM.State.msgsPrecommit s2 (TM.State.round s2 p) q w))))
      (intro q w) (rw [(Eq.symm hmpc) (Eq.symm hrd)]) (exact (hevSub q w))
      (have hroundP2 (= Nat (TM.State.round s1' p) (+ (TM.State.round s2 p) 1))) (rw [(Eq.symm hrd)]) (exact hroundP)
      (refine' (Exists.intro (TM.simPcAny s1' s2 p ev) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponQuorumOfPrecommitsAny s2 (TM.simPcAny s1' s2 p ev) p ev hc2 hnd2 hevSub2 hq
               hroundP2 (TM.other_eq_of_eq Nat (TM.State.round s1) (TM.State.round s2) (TM.State.round s1') p hrd hroundO)
               hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) (Eq.trans hpc' hmpc)
               (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrecommit (TM.simPcAny s1' s2 p ev) r q w)))))
      ;; 7. UponProposalInPrecommitNoDecision
      (rename_i p v r vr hc hv hnd hpr hquorum hround hstepP hstepO hdecP hdecO hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hnd2 (= TM.Val (TM.State.decision s2 p) TM.Val.nilVal)) (rw [(Eq.symm hdc)]) (exact hnd)
      (have hpr2 (TM.State.msgsPropose s2 r (TM.Inst.proposer inst2 r) v vr)) (rw [(Eq.symm hmpr) (Eq.symm hprop)]) (exact hpr)
      (have hquorum2 (TM.Polka (TM.State.msgsPrecommit s2) r v)) (rw [(Eq.symm hmpc)]) (exact hquorum)
      (refine' (Exists.intro (TM.simDecide inst2 s1' s2 v r vr) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.uponProposalInPrecommitNoDecision s2 (TM.simDecide inst2 s1' s2 v r vr) p v r vr hc2 hv hnd2 hpr2 hquorum2
               (Eq.trans hround hrd)
               hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               hdecP (TM.other_eq_of_eq TM.Val (TM.State.decision s1) (TM.State.decision s2) (TM.State.decision s1') p hdc hdecO)
               (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) (Eq.trans hpc' hmpc)
               (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.simDecide inst2 s1' s2 v r vr) r0 q w vr0)))
               (Eq.refl _)
               (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrecommit (TM.simDecide inst2 s1' s2 v r vr) r0 q w)))))
      ;; 8. OnTimeoutPropose
      (rename_i p hc hs hnp hround hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.propose)) (rw [(Eq.symm hst)]) (exact hs)
      (have hnp2 (Not (= TM.Proc p (TM.Inst.proposer inst2 (TM.State.round s2 p))))) (rw [(Eq.symm hprop) (Eq.symm hrd)]) (exact hnp)
      (have hpv2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (Iff (TM.State.msgsPrevote s1' r q w)
                        (Or (TM.State.msgsPrevote s2 r q w)
                            (And (= Nat r (TM.State.round s2 p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))))
      (intro r q w) (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact (hpv' r q w))
      (refine' (Exists.intro (TM.simNoEv s1' s2) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.onTimeoutPropose s2 (TM.simNoEv s1' s2) p hc2 hs2 hnp2
               (Eq.trans hround hrd) hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) hpv2 (Eq.trans hpc' hmpc) (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      ;; 9. OnQuorumOfNilPrevotes
      (rename_i p hc hs hpolka hround hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hs2 (= TM.Step (TM.State.step s2 p) TM.Step.prevote)) (rw [(Eq.symm hst)]) (exact hs)
      (have hpolka2 (TM.Polka (TM.State.msgsPrevote s2) (TM.State.round s2 p) TM.Val.nilVal)) (rw [(Eq.symm hmpv) (Eq.symm hrd)]) (exact hpolka)
      (have hpc2 (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (Iff (TM.State.msgsPrecommit s1' r q w)
                        (Or (TM.State.msgsPrecommit s2 r q w)
                            (And (= Nat r (TM.State.round s2 p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))))
      (intro r q w) (rw [(Eq.symm hmpc) (Eq.symm hrd)]) (exact (hpc' r q w))
      (refine' (Exists.intro (TM.simNilPv inst2 s1' s2 p) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.onQuorumOfNilPrevotes s2 (TM.simNilPv inst2 s1' s2 p) p hc2 hs2 hpolka2
               (Eq.trans hround hrd) hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) hpc2 (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.simNilPv inst2 s1' s2 p) r q w)))
               (Eq.refl _)))
      ;; 10. OnRoundCatchup
      (rename_i p r' evPr evPv evPc hc hnd hgt hevPrSub hevPvSub hevPcSub ht1 hroundP hroundO hstepP hstepO hdec hlv' hlr' hvv' hvr' hmpr' hpv' hpc' hevpr' hepv' hepc')
      (have hc2 (TM.Inst.corr inst2 p)) (rw [(Eq.symm hcorr)]) (exact hc)
      (have hnd2 (Not (= TM.Step (TM.State.step s2 p) TM.Step.decided))) (rw [(Eq.symm hst)]) (exact hnd)
      (have hgt2 (< (TM.State.round s2 p) r')) (rw [(Eq.symm hrd)]) (exact hgt)
      (have hevPrSub2 (forall [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt] (=> (evPr q w vr) (TM.State.msgsPropose s2 r' q w vr))))
      (intro q w vr) (rw [(Eq.symm hmpr)]) (exact (hevPrSub q w vr))
      (have hevPvSub2 (forall [q :- TM.Proc, w :- TM.Val] (=> (evPv q w) (TM.State.msgsPrevote s2 r' q w))))
      (intro q w) (rw [(Eq.symm hmpv)]) (exact (hevPvSub q w))
      (have hevPcSub2 (forall [q :- TM.Proc, w :- TM.Val] (=> (evPc q w) (TM.State.msgsPrecommit s2 r' q w))))
      (intro q w) (rw [(Eq.symm hmpc)]) (exact (hevPcSub q w))
      (refine' (Exists.intro (TM.simCatchup inst2 s1' s2 r' evPr evPv evPc) _))
      (refine' (And.intro _ (TM.sameCore_withEv s1' _ _ _)))
      (exact (TM.StepRel.onRoundCatchup s2 (TM.simCatchup inst2 s1' s2 r' evPr evPv evPc) p r' evPr evPv evPc hc2 hnd2 hgt2 hevPrSub2 hevPvSub2 hevPcSub2 ht1
               hroundP (TM.other_eq_of_eq Nat (TM.State.round s1) (TM.State.round s2) (TM.State.round s1') p hrd hroundO)
               hstepP (TM.other_eq_of_eq TM.Step (TM.State.step s1) (TM.State.step s2) (TM.State.step s1') p hst hstepO)
               (Eq.trans hdec hdc) (Eq.trans hlv' hlv) (Eq.trans hlr' hlr) (Eq.trans hvv' hvv) (Eq.trans hvr' hvr)
               (Eq.trans hmpr' hmpr) (Eq.trans hpv' hmpv) (Eq.trans hpc' hmpc)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.simCatchup inst2 s1' s2 r' evPr evPv evPc) r q w vr)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.simCatchup inst2 s1' s2 r' evPr evPv evPc) r q w)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrecommit (TM.simCatchup inst2 s1' s2 r' evPr evPv evPc) r q w))))))

    (a/theorem TM.reachable_sim_core
      [inst1 :- TM.Inst, inst2 :- TM.Inst,
       hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst1) (TM.Inst.corr inst2)),
       hprop :- (= (=> Nat TM.Proc) (TM.Inst.proposer inst1) (TM.Inst.proposer inst2)),
       c :- Unit, s1 :- TM.State,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst1) c s1)]
      (Exists (fn [s2 :- TM.State] (And (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst2) c s2) (TM.SameCore s1 s2))))
      (induction hr
        :with [(init s has hinit)
               (have hinit2 (TM.Init inst2 s))
               (rcases hinit with [hc rest])
               (refine' (And.intro _ rest))
               (intro p hp) (rw [(Eq.symm hcorr)] at hp) (exact (hc p hp))
               (refine' (Exists.intro s _))
               (refine' (And.intro _ (TM.sameCore_refl s)))
               (apply Writ.RTS.reachable.init) (exact True.intro) (exact hinit2)]
              [(step s s' hr0 hn ih)
               (obtain [s2 hs2] := ih)
               (rcases hs2 with [hr2 hsame])
               (obtain [lbl htr] := hn)
               (obtain [s2' hs2'] := (TM.step_sim_core inst1 inst2 hcorr hprop s s' s2 hsame htr))
               (rcases hs2' with [htr2 hsame'])
               (refine' (Exists.intro s2' _))
               (refine' (And.intro _ hsame'))
               (refine' (Writ.RTS.reachable.step s2 s2' hr2 _))
               (refine' (Exists.intro lbl _))
               (exact htr2)]))

    ;; 5. Unbounded-round n4_f1 Agreement for the .qnt (tlaEvidence = false)
    (a/theorem TM.n4f1_qnt_agreement []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug) (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1QntBug s)))
      (intro c s1 hr1)
      (obtain [s2 hs2] := (TM.reachable_sim_core TM.n4f1QntBug TM.n4f1 (Eq.refl TM.n4f1Corr) (Eq.refl TM.stdProposer) c s1 hr1))
      (rcases hs2 with [hr2 [_ [_ [hdec _]]]])
      (have hag2 (TM.Agreement TM.n4f1 s2)) (exact (TM.n4f1_agreement c s2 hr2))
      (intro p q hp hq hpn hqn)
      (rw [hdec]) (rw [hdec] at hpn) (rw [hdec] at hqn)
      (exact (hag2 p q hp hq hpn hqn)))

    ;; 6. Unbounded-round n4_f1 Validity for the .qnt (tlaEvidence = false)
    (a/theorem TM.n4f1_qnt_validity []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug) (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1QntBug s)))
      (intro c s1 hr1)
      (obtain [s2 hs2] := (TM.reachable_sim_core TM.n4f1QntBug TM.n4f1 (Eq.refl TM.n4f1Corr) (Eq.refl TM.stdProposer) c s1 hr1))
      (rcases hs2 with [hr2 [_ [_ [hdec _]]]])
      (have hval2 (TM.Validity TM.n4f1 s2)) (exact (TM.n4f1_validity c s2 hr2))
      (intro p hp) (rw [hdec]) (exact (hval2 p hp)))])

;; ── Negative kernel refutations (Writ.RTS.not_invariant_of_reachable) ───────────────────

(def ^:private negative-forms
  '[;; Helper witnesses pinning `inst` for implicit parameter unification on TM.StepRel constructors
    (a/theorem TM.corr_n4f2_p1 [] (TM.Inst.corr TM.n4f2Tla TM.Proc.p1) (exact (Or.inl (Eq.refl TM.Proc.p1))))
    (a/theorem TM.corr_n4f2_p2 [] (TM.Inst.corr TM.n4f2Tla TM.Proc.p2) (exact (Or.inr (Eq.refl TM.Proc.p2))))
    (a/theorem TM.corr_n4f2qnt_p1 [] (TM.Inst.corr TM.n4f2QntBug TM.Proc.p1) (exact (Or.inl (Eq.refl TM.Proc.p1))))
    (a/theorem TM.corr_n4f1qnt_p1 [] (TM.Inst.corr TM.n4f1QntBug TM.Proc.p1) (exact (Or.inl (Eq.refl TM.Proc.p1))))
    (a/theorem TM.corr_n4f1qnt_p2 [] (TM.Inst.corr TM.n4f1QntBug TM.Proc.p2) (exact (Or.inr (Or.inl (Eq.refl TM.Proc.p2)))))
    (a/theorem TM.corr_n4f1qnt_p3 [] (TM.Inst.corr TM.n4f1QntBug TM.Proc.p3) (exact (Or.inr (Or.inr (Eq.refl TM.Proc.p3)))))

    ;; Constructive (0-axiom) inequality witnesses and combinators for exact refutation traces
    (a/theorem TM.propose_ne_decided [] (Not (= TM.Step TM.Step.propose TM.Step.decided)) (intro h) (cases h))
    (a/theorem TM.precommit_ne_decided [] (Not (= TM.Step TM.Step.precommit TM.Step.decided)) (intro h) (cases h))
    (a/theorem TM.v0_ne_nil [] (Not (= TM.Val TM.Val.v0 TM.Val.nilVal)) (intro h) (cases h))
    (a/theorem TM.v1_ne_nil [] (Not (= TM.Val TM.Val.v1 TM.Val.nilVal)) (intro h) (cases h))
    (a/theorem TM.nil_ne_v0 [] (Not (= TM.Val TM.Val.nilVal TM.Val.v0)) (intro h) (cases h))
    (a/theorem TM.nil_ne_v1 [] (Not (= TM.Val TM.Val.nilVal TM.Val.v1)) (intro h) (cases h))
    (a/theorem TM.p1_ne_p2 [] (Not (= TM.Proc TM.Proc.p1 TM.Proc.p2)) (intro h) (cases h))
    (a/theorem TM.p1_ne_p3 [] (Not (= TM.Proc TM.Proc.p1 TM.Proc.p3)) (intro h) (cases h))
    (a/theorem TM.p2_ne_p3 [] (Not (= TM.Proc TM.Proc.p2 TM.Proc.p3)) (intro h) (cases h))
    (a/theorem TM.p3_ne_p1 [] (Not (= TM.Proc TM.Proc.p3 TM.Proc.p1)) (intro h) (cases h))
    (a/theorem TM.p3_ne_p2 [] (Not (= TM.Proc TM.Proc.p3 TM.Proc.p2)) (intro h) (cases h))

    (a/theorem TM.eqReflNat [n :- Nat] (= Nat n n) (rfl))

    (a/defn TM.updProc [A :- Type, f :- (=> TM.Proc A), p :- TM.Proc, x :- A] (=> TM.Proc A)
      (fn [q :- TM.Proc]
        (match p
          TM.Proc.p1 (match q TM.Proc.p1 x _ (f q))
          TM.Proc.p2 (match q TM.Proc.p2 x _ (f q))
          TM.Proc.p3 (match q TM.Proc.p3 x _ (f q))
          TM.Proc.p4 (match q TM.Proc.p4 x _ (f q)))))

    (a/theorem TM.updProc_eq [A :- Type, f :- (=> TM.Proc A), p :- TM.Proc, x :- A]
      (= A (TM.updProc A f p x p) x)
      (cases p) (rfl) (rfl) (rfl) (rfl))

    (a/theorem TM.updProc_ne
      [A :- Type, f :- (=> TM.Proc A), p :- TM.Proc, x :- A, q :- TM.Proc, hne :- (Not (= TM.Proc q p))]
      (= A (TM.updProc A f p x q) (f q))
      (cases p)
      (cases q) (exact (False.elim (hne (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (cases q) (rfl) (exact (False.elim (hne (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (cases q) (rfl) (rfl) (exact (False.elim (hne (Eq.refl TM.Proc.p3)))) (rfl)
      (cases q) (rfl) (rfl) (rfl) (exact (False.elim (hne (Eq.refl TM.Proc.p4)))))

    (a/theorem TM.decEqProc [p :- TM.Proc, q :- TM.Proc]
      (Or (= TM.Proc p q) (Not (= TM.Proc p q)))
      (cases p)
      (cases q) (exact (Or.inl (Eq.refl _))) (apply Or.inr) (intro h) (cases h) (apply Or.inr) (intro h) (cases h) (apply Or.inr) (intro h) (cases h)
      (cases q) (apply Or.inr) (intro h) (cases h) (exact (Or.inl (Eq.refl _))) (apply Or.inr) (intro h) (cases h) (apply Or.inr) (intro h) (cases h)
      (cases q) (apply Or.inr) (intro h) (cases h) (apply Or.inr) (intro h) (cases h) (exact (Or.inl (Eq.refl _))) (apply Or.inr) (intro h) (cases h)
      (cases q) (apply Or.inr) (intro h) (cases h) (apply Or.inr) (intro h) (cases h) (apply Or.inr) (intro h) (cases h) (exact (Or.inl (Eq.refl _))))

    (a/theorem TM.step_not_decided_of_upd
      [f :- (=> TM.Proc TM.Step), p :- TM.Proc, st :- TM.Step, q :- TM.Proc,
       hf :- (Not (= TM.Step (f q) TM.Step.decided)),
       hst :- (Not (= TM.Step st TM.Step.decided))]
      (Not (= TM.Step (TM.updProc TM.Step f p st q) TM.Step.decided))
      (rcases (TM.decEqProc q p) with (or hqp hne))
      (subst hqp) (rw [(TM.updProc_eq TM.Step f q st)]) (exact hst)
      (rw [(TM.updProc_ne TM.Step f p st q hne)]) (exact hf))

    (a/defn TM.mkInsertProposal [s :- TM.State, p :- TM.Proc, v :- TM.Val] TM.State
      (TM.State.mk
        (TM.State.round s) (TM.State.step s) (TM.State.decision s)
        (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
          (Or (TM.State.msgsPropose s r q w vr)
              (And (= Nat r (TM.State.round s p))
                   (And (= TM.Proc q p)
                        (And (= TM.Val w (TM.proposalVal (TM.State.validVal s p) v))
                             (= TM.ROpt vr (TM.State.validRound s p)))))))
        (TM.State.msgsPrevote s) (TM.State.msgsPrecommit s)
        (TM.State.evPropose s) (TM.State.evPrevote s) (TM.State.evPrecommit s)))

    (a/theorem TM.reach_insertProposal
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hv :- (TM.Valid v),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.propose),
       hp :- (= TM.Proc (TM.Inst.proposer inst (TM.State.round s p)) p),
       hnoDup :- (forall [w :- TM.Val, vr :- TM.ROpt] (Not (TM.State.msgsPropose s (TM.State.round s p) p w vr)))]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkInsertProposal s p v))
      (refine' (Writ.RTS.reachable.step s (TM.mkInsertProposal s p v) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.insertProposal s (TM.mkInsertProposal s p v) p v hc hv hs hp hnoDup
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (TM.iff_refl (TM.State.msgsPropose (TM.mkInsertProposal s p v) r q w vr)))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _))))

    (a/defn TM.mkUponProposalInPropose [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val, mid :- TM.Val] TM.State
      (TM.State.mk
        (TM.State.round s)
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.prevote)
        (TM.State.decision s) (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.msgsPrevote s r q w)
              (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w mid)))))
        (TM.State.msgsPrecommit s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
          (Or (TM.State.evPropose s r q w vr)
              (And (= Nat r (TM.State.round s p))
                   (And (= TM.Proc q (TM.Inst.proposer inst (TM.State.round s p)))
                        (And (= TM.Val w v) (= TM.ROpt vr TM.ROpt.none))))))
        (TM.State.evPrevote s) (TM.State.evPrecommit s)))

    (a/theorem TM.reach_uponProposalInPropose
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val, mid :- TM.Val,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hv :- (Not (= TM.Val v TM.Val.nilVal)),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.propose),
       hprop :- (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v TM.ROpt.none),
       hmid :- (Or (And (TM.CanPrevotePropose s p v) (= TM.Val mid v))
                   (And (Not (TM.CanPrevotePropose s p v)) (= TM.Val mid TM.Val.nilVal)))]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkUponProposalInPropose inst s p v mid))
      (refine' (Writ.RTS.reachable.step s (TM.mkUponProposalInPropose inst s p v mid) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.uponProposalInPropose s (TM.mkUponProposalInPropose inst s p v mid) p v mid hc hv hs hprop hmid
               (Eq.refl _) (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.prevote)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.prevote q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.msgsPrevote (TM.mkUponProposalInPropose inst s p v mid) r q w)))
               (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.mkUponProposalInPropose inst s p v mid) r q w vr)))
               (Eq.refl _) (Eq.refl _))))

    (a/defn TM.mkUponQuorumOfPrevotesAny [s :- TM.State, p :- TM.Proc, ev :- (=> TM.Proc TM.Val Prop)] TM.State
      (TM.State.mk
        (TM.State.round s)
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.precommit)
        (TM.State.decision s) (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s) (TM.State.msgsPrevote s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.msgsPrecommit s r q w)
              (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))
        (TM.State.evPropose s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s r q w) (And (= Nat r (TM.State.round s p)) (ev q w))))
        (TM.State.evPrecommit s)))

    (a/theorem TM.reach_uponQuorumOfPrevotesAny
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, ev :- (=> TM.Proc TM.Val Prop),
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.prevote),
       hevSub :- (forall [q :- TM.Proc, w :- TM.Val] (=> (ev q w) (TM.State.msgsPrevote s (TM.State.round s p) q w))),
       hq :- (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (ev q w)))))]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkUponQuorumOfPrevotesAny s p ev))
      (refine' (Writ.RTS.reachable.step s (TM.mkUponQuorumOfPrevotesAny s p ev) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.uponQuorumOfPrevotesAny s (TM.mkUponQuorumOfPrevotesAny s p ev) p ev hc hs hevSub hq
               (Eq.refl _) (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.precommit)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.precommit q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.msgsPrecommit (TM.mkUponQuorumOfPrevotesAny s p ev) r q w)))
               (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.mkUponQuorumOfPrevotesAny s p ev) r q w)))
               (Eq.refl _))))

    (a/defn TM.mkUponProposalInPrevoteLock [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val, vr :- TM.ROpt] TM.State
      (TM.State.mk
        (TM.State.round s)
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.precommit)
        (TM.State.decision s)
        (TM.updProc TM.Val (TM.State.lockedVal s) p v)
        (TM.updProc TM.ROpt (TM.State.lockedRound s) p (TM.ROpt.some (TM.State.round s p)))
        (TM.updProc TM.Val (TM.State.validVal s) p v)
        (TM.updProc TM.ROpt (TM.State.validRound s) p (TM.ROpt.some (TM.State.round s p)))
        (TM.State.msgsPropose s) (TM.State.msgsPrevote s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.msgsPrecommit s r q w)
              (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w v)))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
          (Or (TM.State.evPropose s r q w vr0)
              (And (= Nat r (TM.State.round s p))
                   (And (= TM.Proc q (TM.Inst.proposer inst (TM.State.round s p)))
                        (And (= TM.Val w v) (= TM.ROpt vr0 vr))))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s r q w)
              (And (= Nat r (TM.State.round s p)) (And (= TM.Val w v) (TM.State.msgsPrevote s (TM.State.round s p) q v)))))
        (TM.State.evPrecommit s)))

    (a/theorem TM.reach_uponProposalInPrevoteLock
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val, vr :- TM.ROpt,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hv :- (TM.Valid v),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.prevote),
       hprop :- (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v vr),
       hpolka :- (TM.Polka (TM.State.msgsPrevote s) (TM.State.round s p) v)]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkUponProposalInPrevoteLock inst s p v vr))
      (refine' (Writ.RTS.reachable.step s (TM.mkUponProposalInPrevoteLock inst s p v vr) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.uponProposalInPrevoteLock s (TM.mkUponProposalInPrevoteLock inst s p v vr) p v vr hc hv hs hprop hpolka
               (Eq.refl _)
               (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.precommit)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.precommit q hnq))
               (Eq.refl _)
               (TM.updProc_eq TM.Val (TM.State.lockedVal s) p v)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Val (TM.State.lockedVal s) p v q hnq))
               (TM.updProc_eq TM.ROpt (TM.State.lockedRound s) p (TM.ROpt.some (TM.State.round s p)))
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.ROpt (TM.State.lockedRound s) p (TM.ROpt.some (TM.State.round s p)) q hnq))
               (TM.updProc_eq TM.Val (TM.State.validVal s) p v)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Val (TM.State.validVal s) p v q hnq))
               (TM.updProc_eq TM.ROpt (TM.State.validRound s) p (TM.ROpt.some (TM.State.round s p)))
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.ROpt (TM.State.validRound s) p (TM.ROpt.some (TM.State.round s p)) q hnq))
               (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.msgsPrecommit (TM.mkUponProposalInPrevoteLock inst s p v vr) r q w)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.mkUponProposalInPrevoteLock inst s p v vr) r q w vr0)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.mkUponProposalInPrevoteLock inst s p v vr) r q w)))
               (Eq.refl _))))

    (a/defn TM.mkUponQuorumOfPrecommitsAny [s :- TM.State, p :- TM.Proc, ev :- (=> TM.Proc TM.Val Prop)] TM.State
      (TM.State.mk
        (TM.updProc Nat (TM.State.round s) p (+ (TM.State.round s p) 1))
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.propose)
        (TM.State.decision s) (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s) (TM.State.msgsPrevote s) (TM.State.msgsPrecommit s)
        (TM.State.evPropose s) (TM.State.evPrevote s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrecommit s r q w) (And (= Nat r (TM.State.round s p)) (ev q w))))))

    (a/theorem TM.reach_uponQuorumOfPrecommitsAny
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, ev :- (=> TM.Proc TM.Val Prop),
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hnd :- (Not (= TM.Step (TM.State.step s p) TM.Step.decided)),
       hevSub :- (forall [q :- TM.Proc, w :- TM.Val] (=> (ev q w) (TM.State.msgsPrecommit s (TM.State.round s p) q w))),
       hq :- (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (ev q w)))))]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkUponQuorumOfPrecommitsAny s p ev))
      (refine' (Writ.RTS.reachable.step s (TM.mkUponQuorumOfPrecommitsAny s p ev) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.uponQuorumOfPrecommitsAny s (TM.mkUponQuorumOfPrecommitsAny s p ev) p ev hc hnd hevSub hq
               (TM.updProc_eq Nat (TM.State.round s) p (+ (TM.State.round s p) 1))
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne Nat (TM.State.round s) p (+ (TM.State.round s p) 1) q hnq))
               (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.propose)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.propose q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrecommit (TM.mkUponQuorumOfPrecommitsAny s p ev) r q w))))))

    (a/defn TM.mkUponProposalInPrecommitNoDecision [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val, r :- Nat, vr :- TM.ROpt] TM.State
      (TM.State.mk
        (TM.State.round s)
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.decided)
        (TM.updProc TM.Val (TM.State.decision s) p v)
        (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s) (TM.State.msgsPrevote s) (TM.State.msgsPrecommit s)
        (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
          (Or (TM.State.evPropose s r0 q w vr0)
              (And (= Nat r0 r)
                   (And (= TM.Proc q (TM.Inst.proposer inst r))
                        (And (= TM.Val w v) (= TM.ROpt vr0 vr))))))
        (TM.State.evPrevote s)
        (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrecommit s r0 q w)
              (And (= Nat r0 r) (And (= TM.Val w v) (TM.State.msgsPrecommit s r q v)))))))

    (a/theorem TM.reach_uponProposalInPrecommitNoDecision
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, v :- TM.Val, r :- Nat, vr :- TM.ROpt,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hv :- (TM.Valid v),
       hnd :- (= TM.Val (TM.State.decision s p) TM.Val.nilVal),
       hprop :- (TM.State.msgsPropose s r (TM.Inst.proposer inst r) v vr),
       hquorum :- (TM.Polka (TM.State.msgsPrecommit s) r v)]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkUponProposalInPrecommitNoDecision inst s p v r vr))
      (refine' (Writ.RTS.reachable.step s (TM.mkUponProposalInPrecommitNoDecision inst s p v r vr) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.uponProposalInPrecommitNoDecision s (TM.mkUponProposalInPrecommitNoDecision inst s p v r vr) p v r vr
               hc hv hnd hprop hquorum
               (Eq.refl _)
               (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.decided)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.decided q hnq))
               (TM.updProc_eq TM.Val (TM.State.decision s) p v)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Val (TM.State.decision s) p v q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val, vr0 :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.mkUponProposalInPrecommitNoDecision inst s p v r vr) r0 q w vr0)))
               (Eq.refl _)
               (fn [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrecommit (TM.mkUponProposalInPrecommitNoDecision inst s p v r vr) r0 q w))))))

    (a/defn TM.mkOnTimeoutPropose [s :- TM.State, p :- TM.Proc] TM.State
      (TM.State.mk
        (TM.State.round s)
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.prevote)
        (TM.State.decision s) (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.msgsPrevote s r q w)
              (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))
        (TM.State.msgsPrecommit s)
        (TM.State.evPropose s) (TM.State.evPrevote s) (TM.State.evPrecommit s)))

    (a/theorem TM.reach_onTimeoutPropose
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.propose),
       hnp :- (Not (= TM.Proc p (TM.Inst.proposer inst (TM.State.round s p))))]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkOnTimeoutPropose s p))
      (refine' (Writ.RTS.reachable.step s (TM.mkOnTimeoutPropose s p) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.onTimeoutPropose s (TM.mkOnTimeoutPropose s p) p hc hs hnp
               (Eq.refl _)
               (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.prevote)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.prevote q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.msgsPrevote (TM.mkOnTimeoutPropose s p) r q w)))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _))))

    (a/defn TM.mkOnQuorumOfNilPrevotes [inst :- TM.Inst, s :- TM.State, p :- TM.Proc] TM.State
      (TM.State.mk
        (TM.State.round s)
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.precommit)
        (TM.State.decision s) (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s) (TM.State.msgsPrevote s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.msgsPrecommit s r q w)
              (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal)))))
        (TM.State.evPropose s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal)))
              (match (TM.Inst.tlaEvidence inst)
                Bool.true (TM.State.evPrevote s r q w)
                Bool.false (TM.State.evPrecommit s r q w))))
        (TM.State.evPrecommit s)))

    (a/theorem TM.reach_onQuorumOfNilPrevotes
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc,
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hs :- (= TM.Step (TM.State.step s p) TM.Step.prevote),
       hpolka :- (TM.Polka (TM.State.msgsPrevote s) (TM.State.round s p) TM.Val.nilVal)]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkOnQuorumOfNilPrevotes inst s p))
      (refine' (Writ.RTS.reachable.step s (TM.mkOnQuorumOfNilPrevotes inst s p) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.onQuorumOfNilPrevotes s (TM.mkOnQuorumOfNilPrevotes inst s p) p hc hs hpolka
               (Eq.refl _)
               (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.precommit)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.precommit q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.msgsPrecommit (TM.mkOnQuorumOfNilPrevotes inst s p) r q w)))
               (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.mkOnQuorumOfNilPrevotes inst s p) r q w)))
               (Eq.refl _))))

    (a/defn TM.mkOnRoundCatchup
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, r' :- Nat,
       evPr :- (=> TM.Proc TM.Val TM.ROpt Prop),
       evPv :- (=> TM.Proc TM.Val Prop),
       evPc :- (=> TM.Proc TM.Val Prop)] TM.State
      (TM.State.mk
        (TM.updProc Nat (TM.State.round s) p r')
        (TM.updProc TM.Step (TM.State.step s) p TM.Step.propose)
        (TM.State.decision s) (TM.State.lockedVal s) (TM.State.lockedRound s)
        (TM.State.validVal s) (TM.State.validRound s)
        (TM.State.msgsPropose s) (TM.State.msgsPrevote s) (TM.State.msgsPrecommit s)
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
          (Or (TM.State.evPropose s r q w vr) (And (= Nat r r') (evPr q w vr))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrevote s r q w) (And (= Nat r r') (evPv q w))))
        (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
          (Or (TM.State.evPrecommit s r q w)
              (And (= Nat r r')
                   (match (TM.Inst.tlaEvidence inst)
                     Bool.true (evPc q w)
                     Bool.false (evPv q w)))))))

    (a/theorem TM.reach_onRoundCatchup
      [inst :- TM.Inst, s :- TM.State, p :- TM.Proc, r' :- Nat,
       evPr :- (=> TM.Proc TM.Val TM.ROpt Prop),
       evPv :- (=> TM.Proc TM.Val Prop),
       evPc :- (=> TM.Proc TM.Val Prop),
       hr :- (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit s),
       hc :- (TM.Inst.corr inst p),
       hnd :- (Not (= TM.Step (TM.State.step s p) TM.Step.decided)),
       hgt :- (< (TM.State.round s p) r'),
       hevPrSub :- (forall [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt] (=> (evPr q w vr) (TM.State.msgsPropose s r' q w vr))),
       hevPvSub :- (forall [q :- TM.Proc, w :- TM.Val] (=> (evPv q w) (TM.State.msgsPrevote s r' q w))),
       hevPcSub :- (forall [q :- TM.Proc, w :- TM.Val] (=> (evPc q w) (TM.State.msgsPrecommit s r' q w))),
       ht1 :- (TM.HasThreshold1 (fn [q :- TM.Proc]
                                  (Or (Exists (fn [w :- TM.Val] (Exists (fn [vr :- TM.ROpt] (evPr q w vr)))))
                                      (Or (Exists (fn [w :- TM.Val] (evPv q w)))
                                          (Exists (fn [w :- TM.Val] (evPc q w)))))))]
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts inst) Unit.unit (TM.mkOnRoundCatchup inst s p r' evPr evPv evPc))
      (refine' (Writ.RTS.reachable.step s (TM.mkOnRoundCatchup inst s p r' evPr evPv evPc) hr _))
      (refine' (Exists.intro Unit.unit _))
      (exact (TM.StepRel.onRoundCatchup s (TM.mkOnRoundCatchup inst s p r' evPr evPv evPc) p r' evPr evPv evPc
               hc hnd hgt hevPrSub hevPvSub hevPcSub ht1
               (TM.updProc_eq Nat (TM.State.round s) p r')
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne Nat (TM.State.round s) p r' q hnq))
               (TM.updProc_eq TM.Step (TM.State.step s) p TM.Step.propose)
               (fn [q :- TM.Proc, hnq :- (Not (= TM.Proc q p))] (TM.updProc_ne TM.Step (TM.State.step s) p TM.Step.propose q hnq))
               (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt]
                 (TM.iff_refl (TM.State.evPropose (TM.mkOnRoundCatchup inst s p r' evPr evPv evPc) r q w vr)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrevote (TM.mkOnRoundCatchup inst s p r' evPr evPv evPc) r q w)))
               (fn [r :- Nat, q :- TM.Proc, w :- TM.Val]
                 (TM.iff_refl (TM.State.evPrecommit (TM.mkOnRoundCatchup inst s p r' evPr evPv evPc) r q w))))))

    ;; 4. False twin: n4_f2 Agreement IS VIOLATED (exact 8-step round-3 fork with faulty proposer p4!)
    ;; Matches replay-n4f2-fork in writ.quint-tendermint-induction-test step for step:
    ;;   s0: legal Init draw with faulty p3, p4 sending round-3 non-nil proposals/prevotes/precommits for v0 and v1.
    ;;   s1: OnRoundCatchup p1 3 (evPr = msgsPropose[3], threshold1 {p3, p4})
    ;;   s2: OnRoundCatchup p2 3 (evPr = msgsPropose[3], threshold1 {p3, p4})
    ;;   s3: UponProposalInPropose p1 v0 (proposer 3 = p4)
    ;;   s4: UponProposalInPrevoteLock p1 v0 none (polka {p1, p3, p4})
    ;;   s5: UponProposalInPrecommitNoDecision p1 v0 3 none -> decision p1 = v0
    ;;   s6: UponProposalInPropose p2 v1 (proposer 3 = p4)
    ;;   s7: UponProposalInPrevoteLock p2 v1 none (polka {p2, p3, p4})
    ;;   s8: UponProposalInPrecommitNoDecision p2 v1 3 none -> decision p2 = v1 != v0!
    (a/defn TM.isFaultyN4F2 [p :- TM.Proc] Prop
      (Or (= TM.Proc p TM.Proc.p3) (= TM.Proc p TM.Proc.p4)))

    (a/defn TM.forkEvPr3 [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt] Prop
      (And (TM.isFaultyN4F2 q) (And (TM.Valid w) (= TM.ROpt vr TM.ROpt.none))))

    (a/defn TM.empty2 [_ :- TM.Proc, _ :- TM.Val] Prop False)
    (a/defn TM.empty3 [_ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] Prop False)

    (a/theorem TM.empty2_sub [P :- (=> TM.Proc TM.Val Prop)]
      (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.empty2 q w) (P q w)))
      (intro q w h) (exact (False.elim h)))

    (a/theorem TM.empty3_sub [P :- (=> TM.Proc TM.Val TM.ROpt Prop)]
      (forall [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt] (=> (TM.empty3 q w vr) (P q w vr)))
      (intro q w vr h) (exact (False.elim h)))

    (a/defn TM.forkS0 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [_ :- TM.Proc] TM.Step.propose)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, vr :- TM.ROpt] (And (= Nat r 3) (TM.forkEvPr3 q v vr)))
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 3) (And (TM.isFaultyN4F2 q) (TM.Valid v))))
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 3) (And (TM.isFaultyN4F2 q) (TM.Valid v))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.forkS1 [] TM.State (TM.mkOnRoundCatchup TM.n4f2Tla TM.forkS0 TM.Proc.p1 3 TM.forkEvPr3 TM.empty2 TM.empty2))
    (a/defn TM.forkS2 [] TM.State (TM.mkOnRoundCatchup TM.n4f2Tla TM.forkS1 TM.Proc.p2 3 TM.forkEvPr3 TM.empty2 TM.empty2))
    (a/defn TM.forkS3 [] TM.State (TM.mkUponProposalInPropose TM.n4f2Tla TM.forkS2 TM.Proc.p1 TM.Val.v0 TM.Val.v0))
    (a/defn TM.forkS4 [] TM.State (TM.mkUponProposalInPrevoteLock TM.n4f2Tla TM.forkS3 TM.Proc.p1 TM.Val.v0 TM.ROpt.none))
    (a/defn TM.forkS5 [] TM.State (TM.mkUponProposalInPrecommitNoDecision TM.n4f2Tla TM.forkS4 TM.Proc.p1 TM.Val.v0 3 TM.ROpt.none))
    (a/defn TM.forkS6 [] TM.State (TM.mkUponProposalInPropose TM.n4f2Tla TM.forkS5 TM.Proc.p2 TM.Val.v1 TM.Val.v1))
    (a/defn TM.forkS7 [] TM.State (TM.mkUponProposalInPrevoteLock TM.n4f2Tla TM.forkS6 TM.Proc.p2 TM.Val.v1 TM.ROpt.none))
    (a/defn TM.forkS8 [] TM.State (TM.mkUponProposalInPrecommitNoDecision TM.n4f2Tla TM.forkS7 TM.Proc.p2 TM.Val.v1 3 TM.ROpt.none))

    (a/theorem TM.n4f2_corr_not_faulty [q :- TM.Proc, hc :- (TM.Inst.corr TM.n4f2Tla q), hf :- (TM.isFaultyN4F2 q)] False
      (rcases hc with (or h1 h2))
      (subst h1) (rcases hf with (or c1 c2)) (cases c1) (cases c2)
      (subst h2) (rcases hf with (or c1 c2)) (cases c1) (cases c2))

    (a/theorem TM.n4f2_fork_reachable []
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS8)
      ;; Init
      (have hr0 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS0))
      (apply Writ.RTS.reachable.init) (exact True.intro)
      (refine' (And.intro _ (And.intro _ (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, vr :- TM.ROpt, h :- False] h)
                                                    (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h)
                                                               (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h))))))
      (intro q hq)
      (refine' (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Step.propose)
        (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none)
          (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none)
            (And.intro _ (And.intro _ _))))))))))
      (intro r v vr h) (exact (TM.n4f2_corr_not_faulty q hq (And.left (And.right h))))
      (intro r v h) (exact (TM.n4f2_corr_not_faulty q hq (And.left (And.right h))))
      (intro r v h) (exact (TM.n4f2_corr_not_faulty q hq (And.left (And.right h))))
      (refine' (And.intro _ (And.intro _ _)))
      (intro r q vr h) (exact (TM.not_valid_nilVal (And.left (And.right (And.right h)))))
      (intro r q h) (exact (TM.not_valid_nilVal (And.right (And.right h))))
      (intro r q h) (exact (TM.not_valid_nilVal (And.right (And.right h))))
      ;; Shared threshold1 witness for round-3 proposals from {p3, p4}
      (have ht1 (TM.HasThreshold1 (fn [q :- TM.Proc]
                  (Or (Exists (fn [w :- TM.Val] (Exists (fn [vr :- TM.ROpt] (TM.forkEvPr3 q w vr)))))
                      (Or (Exists (fn [w :- TM.Val] (TM.empty2 q w)))
                          (Exists (fn [w :- TM.Val] (TM.empty2 q w))))))))
      (apply Or.inr) (apply Or.inr) (apply Or.inr) (apply Or.inr) (apply Or.inr)
      (refine' (And.intro _ _))
      (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (refine' (Exists.intro TM.ROpt.none _))
      (exact (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.ROpt.none))))
      (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (refine' (Exists.intro TM.ROpt.none _))
      (exact (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.ROpt.none))))
      ;; Step 1: p1 catches up to round 3
      (have hr1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS1))
      (exact (TM.reach_onRoundCatchup TM.n4f2Tla TM.forkS0 TM.Proc.p1 3 TM.forkEvPr3 TM.empty2 TM.empty2 hr0 TM.corr_n4f2_p1
               TM.propose_ne_decided
               (Nat.zero_lt_succ 2)
               (fn [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt, h :- (TM.forkEvPr3 q w vr)] (And.intro (TM.eqReflNat 3) h))
               (TM.empty2_sub (TM.State.msgsPrevote TM.forkS0 3))
               (TM.empty2_sub (TM.State.msgsPrecommit TM.forkS0 3)) ht1))
      ;; Step 2: p2 catches up to round 3
      (have hr2 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS2))
      (exact (TM.reach_onRoundCatchup TM.n4f2Tla TM.forkS1 TM.Proc.p2 3 TM.forkEvPr3 TM.empty2 TM.empty2 hr1 TM.corr_n4f2_p2
               TM.propose_ne_decided
               (Nat.zero_lt_succ 2)
               (fn [q :- TM.Proc, w :- TM.Val, vr :- TM.ROpt, h :- (TM.forkEvPr3 q w vr)] (And.intro (TM.eqReflNat 3) h))
               (TM.empty2_sub (TM.State.msgsPrevote TM.forkS1 3))
               (TM.empty2_sub (TM.State.msgsPrecommit TM.forkS1 3)) ht1))
      ;; Step 3: p1 prevotes v0 on p4's round-3 proposal
      (have hr3 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS3))
      (exact (TM.reach_uponProposalInPropose TM.n4f2Tla TM.forkS2 TM.Proc.p1 TM.Val.v0 TM.Val.v0 hr2 TM.corr_n4f2_p1
               TM.v0_ne_nil
               (Eq.refl TM.Step.propose)
               (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.ROpt.none))))
               (Or.inl (And.intro (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Or.inl (Eq.refl TM.ROpt.none))) (Eq.refl TM.Val.v0)))))
      ;; Step 4: p1 locks and precommits v0 (polka {p1, p3, p4} in round 3)
      (have hp1 (TM.Polka (TM.State.msgsPrevote TM.forkS3) 3 TM.Val.v0))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (Or.inr (And.intro (TM.eqReflNat 3) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0))))
                                                (And.intro (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inl (Eq.refl TM.Val.v0)))))
                                                           (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inl (Eq.refl TM.Val.v0)))))))))))
      (have hr4 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS4))
      (exact (TM.reach_uponProposalInPrevoteLock TM.n4f2Tla TM.forkS3 TM.Proc.p1 TM.Val.v0 TM.ROpt.none hr3 TM.corr_n4f2_p1
               (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Step.prevote)
               (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.ROpt.none))))
               hp1))
      ;; Step 5: p1 decides v0 (precommit quorum {p1, p3, p4} in round 3)
      (have hq1 (TM.Polka (TM.State.msgsPrecommit TM.forkS4) 3 TM.Val.v0))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (Or.inr (And.intro (TM.eqReflNat 3) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0))))
                                                (And.intro (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inl (Eq.refl TM.Val.v0)))))
                                                           (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inl (Eq.refl TM.Val.v0)))))))))))
      (have hr5 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS5))
      (exact (TM.reach_uponProposalInPrecommitNoDecision TM.n4f2Tla TM.forkS4 TM.Proc.p1 TM.Val.v0 3 TM.ROpt.none hr4 TM.corr_n4f2_p1
               (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Val.nilVal)
               (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.ROpt.none))))
               hq1))
      ;; Step 6: p2 prevotes v1 on p4's round-3 proposal
      (have hr6 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS6))
      (exact (TM.reach_uponProposalInPropose TM.n4f2Tla TM.forkS5 TM.Proc.p2 TM.Val.v1 TM.Val.v1 hr5 TM.corr_n4f2_p2
               TM.v1_ne_nil
               (Eq.refl TM.Step.propose)
               (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.ROpt.none))))
               (Or.inl (And.intro (And.intro (Or.inr (Eq.refl TM.Val.v1)) (Or.inl (Eq.refl TM.ROpt.none))) (Eq.refl TM.Val.v1)))))
      ;; Step 7: p2 locks and precommits v1 (polka {p2, p3, p4} in round 3)
      (have hp2 (TM.Polka (TM.State.msgsPrevote TM.forkS6) 3 TM.Val.v1))
      (exact (Or.inr (Or.inr (Or.inr (And.intro (Or.inr (And.intro (TM.eqReflNat 3) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v1))))
                                                (And.intro (Or.inl (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inr (Eq.refl TM.Val.v1))))))
                                                           (Or.inl (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inr (Eq.refl TM.Val.v1))))))))))))
      (have hr7 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS7))
      (exact (TM.reach_uponProposalInPrevoteLock TM.n4f2Tla TM.forkS6 TM.Proc.p2 TM.Val.v1 TM.ROpt.none hr6 TM.corr_n4f2_p2
               (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.Step.prevote)
               (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.ROpt.none))))
               hp2))
      ;; Step 8: p2 decides v1 (precommit quorum {p2, p3, p4} in round 3)
      (have hq2 (TM.Polka (TM.State.msgsPrecommit TM.forkS7) 3 TM.Val.v1))
      (exact (Or.inr (Or.inr (Or.inr (And.intro (Or.inr (And.intro (TM.eqReflNat 3) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v1))))
                                                (And.intro (Or.inl (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inr (Eq.refl TM.Val.v1))))))
                                                           (Or.inl (Or.inl (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inr (Eq.refl TM.Val.v1))))))))))))
      (exact (TM.reach_uponProposalInPrecommitNoDecision TM.n4f2Tla TM.forkS7 TM.Proc.p2 TM.Val.v1 3 TM.ROpt.none hr7 TM.corr_n4f2_p2
               (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.Val.nilVal)
               (And.intro (TM.eqReflNat 3) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (And.intro (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.ROpt.none))))
               hq2)))

    (a/theorem TM.n4f2_not_agreement []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla) (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s))))
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f2Tla)
               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s)) Unit.unit TM.forkS8 TM.n4f2_fork_reachable))
      (intro hag)
      (have hv01 (= TM.Val TM.Val.v0 TM.Val.v1))
      (exact (hag TM.Proc.p1 TM.Proc.p2 (Or.inl (Eq.refl TM.Proc.p1)) (Or.inr (Eq.refl TM.Proc.p2)) TM.v0_ne_nil TM.v1_ne_nil))
      (cases hv01))

    ;; 5. False twin: .qnt buggy OnRoundCatchup (tlaEvidence = false) breaks EvSubMsgs!
    ;; Matches replay-bug-catchup: faulty p3, p4 send round-1 non-nil prevotes (no precommits);
    ;; p1 catches up to round 1, and buggy OnRoundCatchup copies evPv into evPrecommit.
    (a/defn TM.bugCatchupEvPv [q :- TM.Proc, w :- TM.Val] Prop
      (And (TM.isFaultyN4F2 q) (= TM.Val w TM.Val.v0)))

    (a/defn TM.bugCatchupS0 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [_ :- TM.Proc] TM.Step.propose)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 1) (TM.bugCatchupEvPv q v)))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugCatchupS1 [] TM.State
      (TM.mkOnRoundCatchup TM.n4f2QntBug TM.bugCatchupS0 TM.Proc.p1 1 TM.empty3 TM.bugCatchupEvPv TM.empty2))

    (a/theorem TM.qnt_bug_breaks_ev_sub_msgs []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug) (fn [_ :- Unit, s :- TM.State] (TM.EvSubMsgs s))))
      (have hr0 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug) Unit.unit TM.bugCatchupS0))
      (apply Writ.RTS.reachable.init) (exact True.intro)
      (refine' (And.intro _ (And.intro _ (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, vr :- TM.ROpt, h :- False] h)
                                                    (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h)
                                                               (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h))))))
      (intro q hq)
      (refine' (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Step.propose)
        (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none)
          (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none)
            (And.intro (fn [r :- Nat, v :- TM.Val, vr :- TM.ROpt, h :- False] h)
              (And.intro _ (fn [r :- Nat, v :- TM.Val, h :- False] h)))))))))))
      (intro r v h) (exact (TM.n4f2_corr_not_faulty q hq (And.left (And.right h))))
      (refine' (And.intro (fn [r :- Nat, q :- TM.Proc, vr :- TM.ROpt, h :- False] h)
                 (And.intro _ (fn [r :- Nat, q :- TM.Proc, h :- False] h))))
      (intro r q h) (exact (TM.nil_ne_v0 (And.right (And.right h))))
      (have ht1 (TM.HasThreshold1 (fn [q :- TM.Proc]
                  (Or (Exists (fn [w :- TM.Val] (Exists (fn [vr :- TM.ROpt] (TM.empty3 q w vr)))))
                      (Or (Exists (fn [w :- TM.Val] (TM.bugCatchupEvPv q w)))
                          (Exists (fn [w :- TM.Val] (TM.empty2 q w))))))))
      (apply Or.inr) (apply Or.inr) (apply Or.inr) (apply Or.inr) (apply Or.inr)
      (refine' (And.intro _ _))
      (apply Or.inr) (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Eq.refl TM.Val.v0)))
      (apply Or.inr) (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Eq.refl TM.Val.v0)))
      (have hr1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug) Unit.unit TM.bugCatchupS1))
      (exact (TM.reach_onRoundCatchup TM.n4f2QntBug TM.bugCatchupS0 TM.Proc.p1 1 TM.empty3 TM.bugCatchupEvPv TM.empty2 hr0 TM.corr_n4f2qnt_p1
               TM.propose_ne_decided
               (Nat.zero_lt_succ 0)
               (TM.empty3_sub (TM.State.msgsPropose TM.bugCatchupS0 1))
               (fn [q :- TM.Proc, w :- TM.Val, h :- (TM.bugCatchupEvPv q w)] (And.intro (TM.eqReflNat 1) h))
               (TM.empty2_sub (TM.State.msgsPrecommit TM.bugCatchupS0 1)) ht1))
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug)
               (fn [_ :- Unit, s :- TM.State] (TM.EvSubMsgs s)) Unit.unit TM.bugCatchupS1 hr1))
      (intro hev)
      (exact ((And.right hev) 1 TM.Proc.p3 TM.Val.v0 (Or.inr (And.intro (TM.eqReflNat 1) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Eq.refl TM.Val.v0)))))))

    ;; 6. False twin: .qnt buggy OnQuorumOfNilPrevotes (tlaEvidence = false) breaks LockInv!
    ;; Exact 28-step legal quorum progression matching replay-bug-nil-prevotes in
    ;; writ.quint-tendermint-induction-test (no universal proposals, no faulty nilVal votes):
    ;;   Round 0 (10 steps): p1 inserts v0, p1/p2 prevote v0, p3 times out, p1 locks v0 on
    ;;     polka {p1, p2, p4}, p2/p3 precommit nil on {p1(v0), p2(v0), p4(v0)}, p1/p2/p3
    ;;     advance to round 1 on precommit quorum {p2(nil), p3(nil), p4(v1)} (no round-0 v0!).
    ;;   Round 1 (7 steps, proposer p2): p1/p3 time out, precommit nil, p1/p2/p3 advance to round 2.
    ;;   Round 2 (7 steps, proposer p3): p1/p2 time out, precommit nil, p1/p2/p3 advance to round 3.
    ;;   Round 3 (4 steps, proposer p4): p1/p2/p3 all time out -> nil polka {p1, p2, p3}; p1
    ;;     fires buggy OnQuorumOfNilPrevotes, wiping round-0 evPrevote while locked on (0, v0)!
    (a/defn TM.TimeoutRoundState [s :- TM.State, r :- Nat] Prop
      (And (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit s)
           (And (And (= Nat (TM.State.round s TM.Proc.p1) r)
                     (And (= Nat (TM.State.round s TM.Proc.p2) r)
                          (= Nat (TM.State.round s TM.Proc.p3) r)))
                (And (And (= TM.Step (TM.State.step s TM.Proc.p1) TM.Step.propose)
                          (And (= TM.Step (TM.State.step s TM.Proc.p2) TM.Step.propose)
                               (= TM.Step (TM.State.step s TM.Proc.p3) TM.Step.propose)))
                     (And (And (= TM.ROpt (TM.State.lockedRound s TM.Proc.p1) (TM.ROpt.some 0))
                               (= TM.Val (TM.State.lockedVal s TM.Proc.p1) TM.Val.v0))
                          (And (And (forall [k :- Nat] (TM.State.msgsPrevote s k TM.Proc.p4 TM.Val.v0))
                                    (forall [k :- Nat] (TM.State.msgsPrecommit s k TM.Proc.p4 TM.Val.v1)))
                               (forall [q :- TM.Proc] (Not (TM.State.evPrecommit s 0 q TM.Val.v0)))))))))

    (a/defn TM.bugNilInit [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [_ :- TM.Proc] TM.Step.propose)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, q :- TM.Proc, v :- TM.Val] (And (= TM.Proc q TM.Proc.p4) (= TM.Val v TM.Val.v0)))
        (fn [_ :- Nat, q :- TM.Proc, v :- TM.Val] (And (= TM.Proc q TM.Proc.p4) (= TM.Val v TM.Val.v1)))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.r0EvPv [q :- TM.Proc, w :- TM.Val] Prop
      (And (= TM.Val w TM.Val.v0) (Or (= TM.Proc q TM.Proc.p1) (Or (= TM.Proc q TM.Proc.p2) (= TM.Proc q TM.Proc.p4)))))

    (a/defn TM.r0EvPc [q :- TM.Proc, w :- TM.Val] Prop
      (Or (And (= TM.Proc q TM.Proc.p2) (= TM.Val w TM.Val.nilVal))
          (Or (And (= TM.Proc q TM.Proc.p3) (= TM.Val w TM.Val.nilVal))
              (And (= TM.Proc q TM.Proc.p4) (= TM.Val w TM.Val.v1)))))

    (a/defn TM.r0S1 [] TM.State (TM.mkInsertProposal TM.bugNilInit TM.Proc.p1 TM.Val.v0))
    (a/defn TM.r0S2 [] TM.State (TM.mkUponProposalInPropose TM.n4f1QntBug TM.r0S1 TM.Proc.p1 TM.Val.v0 TM.Val.v0))
    (a/defn TM.r0S3 [] TM.State (TM.mkUponProposalInPropose TM.n4f1QntBug TM.r0S2 TM.Proc.p2 TM.Val.v0 TM.Val.v0))
    (a/defn TM.r0S4 [] TM.State (TM.mkOnTimeoutPropose TM.r0S3 TM.Proc.p3))
    (a/defn TM.r0S5 [] TM.State (TM.mkUponProposalInPrevoteLock TM.n4f1QntBug TM.r0S4 TM.Proc.p1 TM.Val.v0 TM.ROpt.none))
    (a/defn TM.r0S6 [] TM.State (TM.mkUponQuorumOfPrevotesAny TM.r0S5 TM.Proc.p2 TM.r0EvPv))
    (a/defn TM.r0S7 [] TM.State (TM.mkUponQuorumOfPrevotesAny TM.r0S6 TM.Proc.p3 TM.r0EvPv))
    (a/defn TM.r0S8 [] TM.State (TM.mkUponQuorumOfPrecommitsAny TM.r0S7 TM.Proc.p1 TM.r0EvPc))
    (a/defn TM.r0S9 [] TM.State (TM.mkUponQuorumOfPrecommitsAny TM.r0S8 TM.Proc.p2 TM.r0EvPc))
    (a/defn TM.r0S10 [] TM.State (TM.mkUponQuorumOfPrecommitsAny TM.r0S9 TM.Proc.p3 TM.r0EvPc))

    (a/theorem TM.n4f1_corr_not_p4 [q :- TM.Proc, hc :- (TM.Inst.corr TM.n4f1QntBug q), hp4 :- (= TM.Proc q TM.Proc.p4)] False
      (rcases hc with (or h1 (or h2 h3)))
      (subst h1) (cases hp4)
      (subst h2) (cases hp4)
      (subst h3) (cases hp4))

    (a/theorem TM.bugNil_round0_to_round1 [] (TM.TimeoutRoundState TM.r0S10 1)
      ;; Init
      (have hr0 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilInit))
      (apply Writ.RTS.reachable.init) (exact True.intro)
      (refine' (And.intro _ (And.intro _ (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, vr :- TM.ROpt, h :- False] h)
                                                    (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h)
                                                               (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h))))))
      (intro q hq)
      (refine' (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Step.propose)
        (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none)
          (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none)
            (And.intro (fn [r :- Nat, v :- TM.Val, vr :- TM.ROpt, h :- False] h)
              (And.intro _ _))))))))))
      (intro r v h) (exact (TM.n4f1_corr_not_p4 q hq (And.left h)))
      (intro r v h) (exact (TM.n4f1_corr_not_p4 q hq (And.left h)))
      (refine' (And.intro (fn [r :- Nat, q :- TM.Proc, vr :- TM.ROpt, h :- False] h)
                 (And.intro _ _)))
      (intro r q h) (exact (TM.nil_ne_v0 (And.right h)))
      (intro r q h) (exact (TM.nil_ne_v1 (And.right h)))
      ;; 1. InsertProposal p1 v0
      (have hr1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S1))
      (exact (TM.reach_insertProposal TM.n4f1QntBug TM.bugNilInit TM.Proc.p1 TM.Val.v0 hr0 TM.corr_n4f1qnt_p1
               (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Step.propose) (Eq.refl TM.Proc.p1)
               (fn [w :- TM.Val, vr :- TM.ROpt, h :- False] h)))
      ;; 2. UponProposalInPropose p1 v0
      (have hpr0 (TM.State.msgsPropose TM.r0S1 0 TM.Proc.p1 TM.Val.v0 TM.ROpt.none))
      (exact (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p1) (And.intro (Eq.refl TM.Val.v0) (Eq.refl TM.ROpt.none))))))
      (have hr2 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S2))
      (exact (TM.reach_uponProposalInPropose TM.n4f1QntBug TM.r0S1 TM.Proc.p1 TM.Val.v0 TM.Val.v0 hr1 TM.corr_n4f1qnt_p1
               TM.v0_ne_nil
               (Eq.refl TM.Step.propose) hpr0
               (Or.inl (And.intro (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Or.inl (Eq.refl TM.ROpt.none))) (Eq.refl TM.Val.v0)))))
      ;; 3. UponProposalInPropose p2 v0
      (have hr3 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S3))
      (exact (TM.reach_uponProposalInPropose TM.n4f1QntBug TM.r0S2 TM.Proc.p2 TM.Val.v0 TM.Val.v0 hr2 TM.corr_n4f1qnt_p2
               TM.v0_ne_nil
               (Eq.refl TM.Step.propose) hpr0
               (Or.inl (And.intro (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Or.inl (Eq.refl TM.ROpt.none))) (Eq.refl TM.Val.v0)))))
      ;; 4. OnTimeoutPropose p3
      (have hr4 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S4))
      (exact (TM.reach_onTimeoutPropose TM.n4f1QntBug TM.r0S3 TM.Proc.p3 hr3 TM.corr_n4f1qnt_p3
               (Eq.refl TM.Step.propose) TM.p3_ne_p1))
      ;; 5. UponProposalInPrevoteLock p1 v0 none (polka {p1, p2, p4})
      (have hpk0 (TM.Polka (TM.State.msgsPrevote TM.r0S4) 0 TM.Val.v0))
      (exact (Or.inr (Or.inl (And.intro (Or.inl (Or.inl (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0))))))
                                        (And.intro (Or.inl (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v0)))))
                                                   (Or.inl (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Eq.refl TM.Val.v0))))))))))
      (have hr5 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S5))
      (exact (TM.reach_uponProposalInPrevoteLock TM.n4f1QntBug TM.r0S4 TM.Proc.p1 TM.Val.v0 TM.ROpt.none hr4 TM.corr_n4f1qnt_p1
               (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Step.prevote) hpr0 hpk0))
      ;; 6 & 7. UponQuorumOfPrevotesAny p2, p3 with {p1(v0), p2(v0), p4(v0)}
      (have hr0PvSub (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.r0EvPv q w) (TM.State.msgsPrevote TM.r0S5 0 q w))))
      (intro q w h) (rcases h with [hw (or h1 (or h2 h4))])
      (subst hw) (subst h1) (exact (Or.inl (Or.inl (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0)))))))
      (subst hw) (subst h2) (exact (Or.inl (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v0))))))
      (subst hw) (subst h4) (exact (Or.inl (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Eq.refl TM.Val.v0))))))
      (have hr0PvQ (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (TM.r0EvPv q w))))))
      (apply Or.inr) (apply Or.inl) (refine' (And.intro _ (And.intro _ _)))
      (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Eq.refl TM.Val.v0) (Or.inl (Eq.refl TM.Proc.p1))))
      (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Eq.refl TM.Val.v0) (Or.inr (Or.inl (Eq.refl TM.Proc.p2)))))
      (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Eq.refl TM.Val.v0) (Or.inr (Or.inr (Eq.refl TM.Proc.p4)))))
      (have hr6 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S6))
      (exact (TM.reach_uponQuorumOfPrevotesAny TM.n4f1QntBug TM.r0S5 TM.Proc.p2 TM.r0EvPv hr5 TM.corr_n4f1qnt_p2 (Eq.refl TM.Step.prevote) hr0PvSub hr0PvQ))
      (have hr7 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S7))
      (exact (TM.reach_uponQuorumOfPrevotesAny TM.n4f1QntBug TM.r0S6 TM.Proc.p3 TM.r0EvPv hr6 TM.corr_n4f1qnt_p3 (Eq.refl TM.Step.prevote) hr0PvSub hr0PvQ))
      ;; 8, 9, 10. UponQuorumOfPrecommitsAny p1, p2, p3 with {p2(nil), p3(nil), p4(v1)}
      (have hr0PcSub (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.r0EvPc q w) (TM.State.msgsPrecommit TM.r0S7 0 q w))))
      (intro q w h) (rcases h with (or [h2 hw] (or [h3 hw] [h4 hw])))
      (subst h2) (subst hw) (exact (Or.inl (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.nilVal))))))
      (subst h3) (subst hw) (exact (Or.inr (And.intro (TM.eqReflNat 0) (And.intro (Eq.refl TM.Proc.p3) (Eq.refl TM.Val.nilVal)))))
      (subst h4) (subst hw) (exact (Or.inl (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Eq.refl TM.Val.v1))))))
      (have hr0PcQ (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (TM.r0EvPc q w))))))
      (apply Or.inr) (apply Or.inr) (apply Or.inr) (refine' (And.intro _ (And.intro _ _)))
      (refine' (Exists.intro TM.Val.nilVal _)) (exact (Or.inl (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.nilVal))))
      (refine' (Exists.intro TM.Val.nilVal _)) (exact (Or.inr (Or.inl (And.intro (Eq.refl TM.Proc.p3) (Eq.refl TM.Val.nilVal)))))
      (refine' (Exists.intro TM.Val.v1 _)) (exact (Or.inr (Or.inr (And.intro (Eq.refl TM.Proc.p4) (Eq.refl TM.Val.v1)))))
      (have hr8 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S8))
      (exact (TM.reach_uponQuorumOfPrecommitsAny TM.n4f1QntBug TM.r0S7 TM.Proc.p1 TM.r0EvPc hr7 TM.corr_n4f1qnt_p1
               TM.precommit_ne_decided hr0PcSub hr0PcQ))
      (have hr9 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S9))
      (exact (TM.reach_uponQuorumOfPrecommitsAny TM.n4f1QntBug TM.r0S8 TM.Proc.p2 TM.r0EvPc hr8 TM.corr_n4f1qnt_p2
               TM.precommit_ne_decided hr0PcSub hr0PcQ))
      (have hr10 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.r0S10))
      (exact (TM.reach_uponQuorumOfPrecommitsAny TM.n4f1QntBug TM.r0S9 TM.Proc.p3 TM.r0EvPc hr9 TM.corr_n4f1qnt_p3
               TM.precommit_ne_decided hr0PcSub hr0PcQ))
      ;; Package TM.TimeoutRoundState TM.r0S10 1
      (have hnoV0 (forall [q :- TM.Proc] (Not (TM.r0EvPc q TM.Val.v0))))
      (intro q h) (rcases h with (or [_ hw] (or [_ hw] [_ hw]))) (cases hw) (cases hw) (cases hw)
      (refine' (And.intro hr10 (And.intro (And.intro (TM.eqReflNat 1) (And.intro (TM.eqReflNat 1) (TM.eqReflNat 1)))
        (And.intro (And.intro (Eq.refl TM.Step.propose) (And.intro (Eq.refl TM.Step.propose) (Eq.refl TM.Step.propose)))
          (And.intro (And.intro (Eq.refl (TM.ROpt.some 0)) (Eq.refl TM.Val.v0))
            (And.intro (And.intro _ _) _))))))
      (intro k) (exact (Or.inl (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Eq.refl TM.Val.v0))))))
      (intro k) (exact (Or.inl (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Eq.refl TM.Val.v1))))))
      (intro q h) (rcases h with (or (or (or hf [_ h1]) [_ h2]) [_ h3]))
      (exact hf) (exact (hnoV0 q h1)) (exact (hnoV0 q h2)) (exact (hnoV0 q h3)))

    ;; Generic 7-step timeout-round advancement (r -> r+1) matching advance-timeout-round in Clojure
    (a/defn TM.advEvPv [q1 :- TM.Proc, q2 :- TM.Proc, q :- TM.Proc, w :- TM.Val] Prop
      (Or (And (= TM.Proc q q1) (= TM.Val w TM.Val.nilVal))
          (Or (And (= TM.Proc q q2) (= TM.Val w TM.Val.nilVal))
              (And (= TM.Proc q TM.Proc.p4) (= TM.Val w TM.Val.v0)))))

    (a/defn TM.advEvPc [q1 :- TM.Proc, q2 :- TM.Proc, q :- TM.Proc, w :- TM.Val] Prop
      (Or (And (= TM.Proc q q1) (= TM.Val w TM.Val.nilVal))
          (Or (And (= TM.Proc q q2) (= TM.Val w TM.Val.nilVal))
              (And (= TM.Proc q TM.Proc.p4) (= TM.Val w TM.Val.v1)))))

    (a/defn TM.advS1 [s :- TM.State, q1 :- TM.Proc] TM.State (TM.mkOnTimeoutPropose s q1))
    (a/defn TM.advS2 [s :- TM.State, q1 :- TM.Proc, q2 :- TM.Proc] TM.State (TM.mkOnTimeoutPropose (TM.advS1 s q1) q2))
    (a/defn TM.advS3 [s :- TM.State, q1 :- TM.Proc, q2 :- TM.Proc] TM.State (TM.mkUponQuorumOfPrevotesAny (TM.advS2 s q1 q2) q1 (TM.advEvPv q1 q2)))
    (a/defn TM.advS4 [s :- TM.State, q1 :- TM.Proc, q2 :- TM.Proc] TM.State (TM.mkUponQuorumOfPrevotesAny (TM.advS3 s q1 q2) q2 (TM.advEvPv q1 q2)))
    (a/defn TM.advS5 [s :- TM.State, q1 :- TM.Proc, q2 :- TM.Proc] TM.State (TM.mkUponQuorumOfPrecommitsAny (TM.advS4 s q1 q2) TM.Proc.p1 (TM.advEvPc q1 q2)))
    (a/defn TM.advS6 [s :- TM.State, q1 :- TM.Proc, q2 :- TM.Proc] TM.State (TM.mkUponQuorumOfPrecommitsAny (TM.advS5 s q1 q2) TM.Proc.p2 (TM.advEvPc q1 q2)))
    (a/defn TM.advS7 [s :- TM.State, q1 :- TM.Proc, q2 :- TM.Proc] TM.State (TM.mkUponQuorumOfPrecommitsAny (TM.advS6 s q1 q2) TM.Proc.p3 (TM.advEvPc q1 q2)))

    (a/theorem TM.reach_advance_timeout_round
      [s :- TM.State, r :- Nat, q1 :- TM.Proc, q2 :- TM.Proc,
       hs :- (TM.TimeoutRoundState s r),
       hc1 :- (TM.Inst.corr TM.n4f1QntBug q1),
       hc2 :- (TM.Inst.corr TM.n4f1QntBug q2),
       hne12 :- (Not (= TM.Proc q1 q2)),
       hnp1 :- (Not (= TM.Proc q1 (TM.stdProposer r))),
       hnp2 :- (Not (= TM.Proc q2 (TM.stdProposer r))),
       hq :- (TM.HasQuorum (fn [q :- TM.Proc] (Or (= TM.Proc q q1) (Or (= TM.Proc q q2) (= TM.Proc q TM.Proc.p4))))),
       hrq1 :- (= Nat (TM.State.round s q1) r),
       hrq2 :- (= Nat (TM.State.round s q2) r),
       hsq1 :- (= TM.Step (TM.State.step s q1) TM.Step.propose),
       hsq2 :- (= TM.Step (TM.State.step s q2) TM.Step.propose)]
      (Exists (fn [s' :- TM.State] (TM.TimeoutRoundState s' (+ r 1))))
      (rcases hs with [hr [[hr1 [hr2 hr3]] [[hs1 [hs2 hs3]] [[hlr hlv] [[hp4v hp4c] hnoEvPc]]]]])
      (have hne21 (Not (= TM.Proc q2 q1))) (intro h) (exact (hne12 (Eq.symm h)))
      ;; 1. q1 times out
      (have hnp1' (Not (= TM.Proc q1 (TM.Inst.proposer TM.n4f1QntBug (TM.State.round s q1)))))
      (rw [hrq1]) (exact hnp1)
      (have h1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS1 s q1)))
      (exact (TM.reach_onTimeoutPropose TM.n4f1QntBug s q1 hr hc1 hsq1 hnp1'))
      ;; 2. q2 times out
      (have hs1q2 (= TM.Step (TM.State.step (TM.advS1 s q1) q2) TM.Step.propose))
      (exact (Eq.trans (TM.updProc_ne TM.Step (TM.State.step s) q1 TM.Step.prevote q2 hne21) hsq2))
      (have hr1q2 (= Nat (TM.State.round (TM.advS1 s q1) q2) r)) (exact hrq2)
      (have hnp2' (Not (= TM.Proc q2 (TM.Inst.proposer TM.n4f1QntBug (TM.State.round (TM.advS1 s q1) q2)))))
      (rw [hr1q2]) (exact hnp2)
      (have h2 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS2 s q1 q2)))
      (exact (TM.reach_onTimeoutPropose TM.n4f1QntBug (TM.advS1 s q1) q2 h1 hc2 hs1q2 hnp2'))
      ;; Prevote quorum {q1(nil), q2(nil), p4(v0)} in round r
      (have hevPvSubR (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPv q1 q2 q w) (TM.State.msgsPrevote (TM.advS2 s q1 q2) r q w))))
      (intro q w h) (rcases h with (or [hqq1 hw] (or [hqq2 hw] [hqp4 hw])))
      (subst hqq1) (subst hw) (exact (Or.inl (Or.inr (And.intro (Eq.symm hrq1) (And.intro (Eq.refl q) (Eq.refl TM.Val.nilVal))))))
      (subst hqq2) (subst hw) (exact (Or.inr (And.intro (Eq.symm hrq2) (And.intro (Eq.refl q) (Eq.refl TM.Val.nilVal)))))
      (subst hqp4) (subst hw) (exact (Or.inl (Or.inl (hp4v r))))
      (have hevPvQ (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (TM.advEvPv q1 q2 q w))))))
      (refine' (TM.quorum_mono (fn [q :- TM.Proc] (Or (= TM.Proc q q1) (Or (= TM.Proc q q2) (= TM.Proc q TM.Proc.p4))))
                 (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (TM.advEvPv q1 q2 q w)))) _ hq))
      (intro q h) (rcases h with (or h1q (or h2q h4q)))
      (refine' (Exists.intro TM.Val.nilVal _)) (exact (Or.inl (And.intro h1q (Eq.refl TM.Val.nilVal))))
      (refine' (Exists.intro TM.Val.nilVal _)) (exact (Or.inr (Or.inl (And.intro h2q (Eq.refl TM.Val.nilVal)))))
      (refine' (Exists.intro TM.Val.v0 _)) (exact (Or.inr (Or.inr (And.intro h4q (Eq.refl TM.Val.v0)))))
      ;; 3. q1 precommits nil on prevote quorum
      (have hs2q1 (= TM.Step (TM.State.step (TM.advS2 s q1 q2) q1) TM.Step.prevote))
      (exact (Eq.trans (TM.updProc_ne TM.Step (TM.State.step (TM.advS1 s q1)) q2 TM.Step.prevote q1 hne12)
                       (TM.updProc_eq TM.Step (TM.State.step s) q1 TM.Step.prevote)))
      (have hr2q1 (= Nat (TM.State.round (TM.advS2 s q1 q2) q1) r)) (exact hrq1)
      (have hevPvSub1 (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPv q1 q2 q w) (TM.State.msgsPrevote (TM.advS2 s q1 q2) (TM.State.round (TM.advS2 s q1 q2) q1) q w))))
      (intro q w h) (rw [hr2q1]) (exact (hevPvSubR q w h))
      (have h3 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS3 s q1 q2)))
      (exact (TM.reach_uponQuorumOfPrevotesAny TM.n4f1QntBug (TM.advS2 s q1 q2) q1 (TM.advEvPv q1 q2) h2 hc1 hs2q1 hevPvSub1 hevPvQ))
      ;; 4. q2 precommits nil on prevote quorum
      (have hs3q2 (= TM.Step (TM.State.step (TM.advS3 s q1 q2) q2) TM.Step.prevote))
      (exact (Eq.trans (TM.updProc_ne TM.Step (TM.State.step (TM.advS2 s q1 q2)) q1 TM.Step.precommit q2 hne21)
                       (TM.updProc_eq TM.Step (TM.State.step (TM.advS1 s q1)) q2 TM.Step.prevote)))
      (have hr3q2 (= Nat (TM.State.round (TM.advS3 s q1 q2) q2) r)) (exact hrq2)
      (have hevPvSub2 (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPv q1 q2 q w) (TM.State.msgsPrevote (TM.advS3 s q1 q2) (TM.State.round (TM.advS3 s q1 q2) q2) q w))))
      (intro q w h) (rw [hr3q2]) (exact (hevPvSubR q w h))
      (have h4 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS4 s q1 q2)))
      (exact (TM.reach_uponQuorumOfPrevotesAny TM.n4f1QntBug (TM.advS3 s q1 q2) q2 (TM.advEvPv q1 q2) h3 hc2 hs3q2 hevPvSub2 hevPvQ))
      ;; Precommit quorum {q1(nil), q2(nil), p4(v1)} in round r
      (have hevPcSubR (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPc q1 q2 q w) (TM.State.msgsPrecommit (TM.advS4 s q1 q2) r q w))))
      (intro q w h) (rcases h with (or [hqq1 hw] (or [hqq2 hw] [hqp4 hw])))
      (subst hqq1) (subst hw) (exact (Or.inl (Or.inr (And.intro (Eq.symm hrq1) (And.intro (Eq.refl q) (Eq.refl TM.Val.nilVal))))))
      (subst hqq2) (subst hw) (exact (Or.inr (And.intro (Eq.symm hrq2) (And.intro (Eq.refl q) (Eq.refl TM.Val.nilVal)))))
      (subst hqp4) (subst hw) (exact (Or.inl (Or.inl (hp4c r))))
      (have hevPcQ (TM.HasQuorum (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (TM.advEvPc q1 q2 q w))))))
      (refine' (TM.quorum_mono (fn [q :- TM.Proc] (Or (= TM.Proc q q1) (Or (= TM.Proc q q2) (= TM.Proc q TM.Proc.p4))))
                 (fn [q :- TM.Proc] (Exists (fn [w :- TM.Val] (TM.advEvPc q1 q2 q w)))) _ hq))
      (intro q h) (rcases h with (or h1q (or h2q h4q)))
      (refine' (Exists.intro TM.Val.nilVal _)) (exact (Or.inl (And.intro h1q (Eq.refl TM.Val.nilVal))))
      (refine' (Exists.intro TM.Val.nilVal _)) (exact (Or.inr (Or.inl (And.intro h2q (Eq.refl TM.Val.nilVal)))))
      (refine' (Exists.intro TM.Val.v1 _)) (exact (Or.inr (Or.inr (And.intro h4q (Eq.refl TM.Val.v1)))))
      ;; Helper: step in advS4 is never decided for any process starting in propose
      (have hnd4 (forall [p :- TM.Proc] (=> (= TM.Step (TM.State.step s p) TM.Step.propose) (Not (= TM.Step (TM.State.step (TM.advS4 s q1 q2) p) TM.Step.decided)))))
      (intro p hsp)
      (have hpvNd (Not (= TM.Step TM.Step.prevote TM.Step.decided))) (intro h) (cases h)
      (have hpcNd (Not (= TM.Step TM.Step.precommit TM.Step.decided))) (intro h) (cases h)
      (have hprNd (Not (= TM.Step (TM.State.step s p) TM.Step.decided))) (rw [hsp]) (intro h) (cases h)
      (exact (TM.step_not_decided_of_upd (TM.State.step (TM.advS3 s q1 q2)) q2 TM.Step.precommit p
               (TM.step_not_decided_of_upd (TM.State.step (TM.advS2 s q1 q2)) q1 TM.Step.precommit p
                 (TM.step_not_decided_of_upd (TM.State.step (TM.advS1 s q1)) q2 TM.Step.prevote p
                   (TM.step_not_decided_of_upd (TM.State.step s) q1 TM.Step.prevote p hprNd hpvNd) hpvNd) hpcNd) hpcNd))
      ;; 5. p1 advances to r+1
      (have hr4p1 (= Nat (TM.State.round (TM.advS4 s q1 q2) TM.Proc.p1) r)) (exact hr1)
      (have hevPcSub1 (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPc q1 q2 q w) (TM.State.msgsPrecommit (TM.advS4 s q1 q2) (TM.State.round (TM.advS4 s q1 q2) TM.Proc.p1) q w))))
      (intro q w h) (rw [hr4p1]) (exact (hevPcSubR q w h))
      (have h5 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS5 s q1 q2)))
      (exact (TM.reach_uponQuorumOfPrecommitsAny TM.n4f1QntBug (TM.advS4 s q1 q2) TM.Proc.p1 (TM.advEvPc q1 q2) h4 TM.corr_n4f1qnt_p1 (hnd4 TM.Proc.p1 hs1) hevPcSub1 hevPcQ))
      ;; 6. p2 advances to r+1
      (have hr5p2 (= Nat (TM.State.round (TM.advS5 s q1 q2) TM.Proc.p2) r))
      (exact hr2)
      (have hnd5p2 (Not (= TM.Step (TM.State.step (TM.advS5 s q1 q2) TM.Proc.p2) TM.Step.decided)))
      (exact (hnd4 TM.Proc.p2 hs2))
      (have hevPcSub2 (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPc q1 q2 q w) (TM.State.msgsPrecommit (TM.advS5 s q1 q2) (TM.State.round (TM.advS5 s q1 q2) TM.Proc.p2) q w))))
      (intro q w h) (rw [hr5p2]) (exact (hevPcSubR q w h))
      (have h6 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS6 s q1 q2)))
      (exact (TM.reach_uponQuorumOfPrecommitsAny TM.n4f1QntBug (TM.advS5 s q1 q2) TM.Proc.p2 (TM.advEvPc q1 q2) h5 TM.corr_n4f1qnt_p2 hnd5p2 hevPcSub2 hevPcQ))
      ;; 7. p3 advances to r+1
      (have hr6p3 (= Nat (TM.State.round (TM.advS6 s q1 q2) TM.Proc.p3) r))
      (exact hr3)
      (have hnd6p3 (Not (= TM.Step (TM.State.step (TM.advS6 s q1 q2) TM.Proc.p3) TM.Step.decided)))
      (exact (hnd4 TM.Proc.p3 hs3))
      (have hevPcSub3 (forall [q :- TM.Proc, w :- TM.Val] (=> (TM.advEvPc q1 q2 q w) (TM.State.msgsPrecommit (TM.advS6 s q1 q2) (TM.State.round (TM.advS6 s q1 q2) TM.Proc.p3) q w))))
      (intro q w h) (rw [hr6p3]) (exact (hevPcSubR q w h))
      (have h7 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.advS7 s q1 q2)))
      (exact (TM.reach_uponQuorumOfPrecommitsAny TM.n4f1QntBug (TM.advS6 s q1 q2) TM.Proc.p3 (TM.advEvPc q1 q2) h6 TM.corr_n4f1qnt_p3 hnd6p3 hevPcSub3 hevPcQ))
      ;; Package TM.TimeoutRoundState (TM.advS7 s q1 q2) (r + 1)
      (have hnoV0 (forall [q :- TM.Proc] (Not (TM.advEvPc q1 q2 q TM.Val.v0))))
      (intro q h) (rcases h with (or [_ hw] (or [_ hw] [_ hw]))) (cases hw) (cases hw) (cases hw)
      (refine' (Exists.intro (TM.advS7 s q1 q2) _))
      (refine' (And.intro h7 (And.intro (And.intro _ (And.intro _ _))
        (And.intro (And.intro (Eq.refl TM.Step.propose) (And.intro (Eq.refl TM.Step.propose) (Eq.refl TM.Step.propose)))
          (And.intro (And.intro hlr hlv)
            (And.intro (And.intro _ _) _))))))
      (exact (congrArg (fn [n :- Nat] (+ n 1)) hr1))
      (exact (congrArg (fn [n :- Nat] (+ n 1)) hr2))
      (exact (congrArg (fn [n :- Nat] (+ n 1)) hr3))
      (intro k) (exact (Or.inl (Or.inl (hp4v k))))
      (intro k) (exact (Or.inl (Or.inl (hp4c k))))
      (intro q h) (rcases h with (or (or (or ho [_ h1p]) [_ h2p]) [_ h3p]))
      (exact (hnoEvPc q ho)) (exact (hnoV0 q h1p)) (exact (hnoV0 q h2p)) (exact (hnoV0 q h3p)))

    ;; Round 3 (proposer p4): p1, p2, p3 all time out -> nil polka {p1, p2, p3}; p1 fires buggy OnQuorumOfNilPrevotes
    (a/defn TM.r3S1 [s :- TM.State] TM.State (TM.mkOnTimeoutPropose s TM.Proc.p1))
    (a/defn TM.r3S2 [s :- TM.State] TM.State (TM.mkOnTimeoutPropose (TM.r3S1 s) TM.Proc.p2))
    (a/defn TM.r3S3 [s :- TM.State] TM.State (TM.mkOnTimeoutPropose (TM.r3S2 s) TM.Proc.p3))
    (a/defn TM.r3Final [s :- TM.State] TM.State (TM.mkOnQuorumOfNilPrevotes TM.n4f1QntBug (TM.r3S3 s) TM.Proc.p1))

    (a/theorem TM.qnt_bug_breaks_ev_polka []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug) (fn [_ :- Unit, s :- TM.State] (TM.LockInv TM.n4f1QntBug s))))
      ;; Round 0 -> Round 1 (10 steps)
      (have hsR1 (TM.TimeoutRoundState TM.r0S10 1))
      (exact TM.bugNil_round0_to_round1)
      ;; Round 1 -> Round 2 (7 steps, proposer 1 = p2, non-proposers {p1, p3})
      (have hq13 (TM.HasQuorum (fn [q :- TM.Proc] (Or (= TM.Proc q TM.Proc.p1) (Or (= TM.Proc q TM.Proc.p3) (= TM.Proc q TM.Proc.p4))))))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (Or.inl (Eq.refl TM.Proc.p1)) (And.intro (Or.inr (Or.inl (Eq.refl TM.Proc.p3))) (Or.inr (Or.inr (Eq.refl TM.Proc.p4)))))))))
      (obtain [sR2 hsR2] := (TM.reach_advance_timeout_round TM.r0S10 1 TM.Proc.p1 TM.Proc.p3 hsR1
                              TM.corr_n4f1qnt_p1 TM.corr_n4f1qnt_p3
                              TM.p1_ne_p3 TM.p1_ne_p2 TM.p3_ne_p2
                              hq13 (TM.eqReflNat 1) (TM.eqReflNat 1) (Eq.refl TM.Step.propose) (Eq.refl TM.Step.propose)))
      ;; Round 2 -> Round 3 (7 steps, proposer 2 = p3, non-proposers {p1, p2})
      (have hq12 (TM.HasQuorum (fn [q :- TM.Proc] (Or (= TM.Proc q TM.Proc.p1) (Or (= TM.Proc q TM.Proc.p2) (= TM.Proc q TM.Proc.p4))))))
      (exact (Or.inr (Or.inl (And.intro (Or.inl (Eq.refl TM.Proc.p1)) (And.intro (Or.inr (Or.inl (Eq.refl TM.Proc.p2))) (Or.inr (Or.inr (Eq.refl TM.Proc.p4))))))))
      (rcases hsR2 with [hrR2 [[hr2p1 [hr2p2 hr2p3]] [[hs2p1 [hs2p2 hs2p3]] [[hlr2 hlv2] [[hp4v2 hp4c2] hnoEvPc2]]]]])
      (have hsR2pack (TM.TimeoutRoundState sR2 2))
      (exact (And.intro hrR2 (And.intro (And.intro hr2p1 (And.intro hr2p2 hr2p3))
               (And.intro (And.intro hs2p1 (And.intro hs2p2 hs2p3))
                 (And.intro (And.intro hlr2 hlv2) (And.intro (And.intro hp4v2 hp4c2) hnoEvPc2))))))
      (obtain [sR3 hsR3] := (TM.reach_advance_timeout_round sR2 2 TM.Proc.p1 TM.Proc.p2 hsR2pack
                              TM.corr_n4f1qnt_p1 TM.corr_n4f1qnt_p2
                              TM.p1_ne_p2 TM.p1_ne_p3 TM.p2_ne_p3
                              hq12 hr2p1 hr2p2 hs2p1 hs2p2))
      ;; Round 3 (4 steps, proposer 3 = p4): p1, p2, p3 time out, then p1 takes buggy OnQuorumOfNilPrevotes
      (rcases hsR3 with [hrR3 [[hr3p1 [hr3p2 hr3p3]] [[hs3p1 [hs3p2 hs3p3]] [[hlr3 hlv3] [_ hnoEvPc3]]]]])
      (have hnp3p1 (Not (= TM.Proc TM.Proc.p1 (TM.Inst.proposer TM.n4f1QntBug (TM.State.round sR3 TM.Proc.p1)))))
      (rw [hr3p1]) (intro h) (cases h)
      (have hst1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.r3S1 sR3)))
      (exact (TM.reach_onTimeoutPropose TM.n4f1QntBug sR3 TM.Proc.p1 hrR3 TM.corr_n4f1qnt_p1 hs3p1 hnp3p1))
      (have hr3a2 (= Nat (TM.State.round (TM.r3S1 sR3) TM.Proc.p2) 3)) (exact hr3p2)
      (have hnp3p2 (Not (= TM.Proc TM.Proc.p2 (TM.Inst.proposer TM.n4f1QntBug (TM.State.round (TM.r3S1 sR3) TM.Proc.p2)))))
      (rw [hr3a2]) (intro h) (cases h)
      (have hst2 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.r3S2 sR3)))
      (exact (TM.reach_onTimeoutPropose TM.n4f1QntBug (TM.r3S1 sR3) TM.Proc.p2 hst1 TM.corr_n4f1qnt_p2 hs3p2 hnp3p2))
      (have hr3b3 (= Nat (TM.State.round (TM.r3S2 sR3) TM.Proc.p3) 3)) (exact hr3p3)
      (have hnp3p3 (Not (= TM.Proc TM.Proc.p3 (TM.Inst.proposer TM.n4f1QntBug (TM.State.round (TM.r3S2 sR3) TM.Proc.p3)))))
      (rw [hr3b3]) (intro h) (cases h)
      (have hst3 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.r3S3 sR3)))
      (exact (TM.reach_onTimeoutPropose TM.n4f1QntBug (TM.r3S2 sR3) TM.Proc.p3 hst2 TM.corr_n4f1qnt_p3 hs3p3 hnp3p3))
      (have hr3c1 (= Nat (TM.State.round (TM.r3S3 sR3) TM.Proc.p1) 3)) (exact hr3p1)
      (have hpkNil (TM.Polka (TM.State.msgsPrevote (TM.r3S3 sR3)) (TM.State.round (TM.r3S3 sR3) TM.Proc.p1) TM.Val.nilVal))
      (rw [hr3c1])
      (exact (Or.inl (And.intro (Or.inl (Or.inl (Or.inr (And.intro (Eq.symm hr3p1) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.nilVal))))))
                                (And.intro (Or.inl (Or.inr (And.intro (Eq.symm hr3p2) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.nilVal)))))
                                           (Or.inr (And.intro (Eq.symm hr3p3) (And.intro (Eq.refl TM.Proc.p3) (Eq.refl TM.Val.nilVal))))))))
      (have hfinal (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit (TM.r3Final sR3)))
      (exact (TM.reach_onQuorumOfNilPrevotes TM.n4f1QntBug (TM.r3S3 sR3) TM.Proc.p1 hst3 TM.corr_n4f1qnt_p1 (Eq.refl TM.Step.prevote) hpkNil))
      ;; In r3Final sR3, lockedRound p1 = some 0 and lockedVal p1 = v0, yet evPrevote has NO (0, _, v0) entry!
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug)
               (fn [_ :- Unit, s :- TM.State] (TM.LockInv TM.n4f1QntBug s)) Unit.unit (TM.r3Final sR3) hfinal))
      (intro hlock)
      (have hpk (TM.Polka (TM.State.evPrevote (TM.r3Final sR3)) 0 TM.Val.v0))
      (have hpkRaw (TM.Polka (TM.State.evPrevote (TM.r3Final sR3)) 0 (TM.State.lockedVal (TM.r3Final sR3) TM.Proc.p1)))
      (exact (And.right (And.right (And.right ((And.left (And.right (hlock TM.Proc.p1 (Or.inl (Eq.refl TM.Proc.p1))))) 0 hlr3)))))
      (have hlvF (= TM.Val (TM.State.lockedVal (TM.r3Final sR3) TM.Proc.p1) TM.Val.v0)) (exact hlv3)
      (rw [hlvF] at hpkRaw) (exact hpkRaw)
      (have hnoEvPv (forall [q :- TM.Proc] (Not (TM.State.evPrevote (TM.r3Final sR3) 0 q TM.Val.v0))))
      (intro q h) (rcases h with (or [_ [hv0nil _]] hepc))
      (cases hv0nil)
      (exact (hnoEvPc3 q hepc))
      (unfold TM.Polka TM.HasQuorum at hpk)
      (rcases hpk with (or [h1 _] (or [h1 _] (or [h1 _] [h2 _]))))
      (exact (hnoEvPv TM.Proc.p1 h1))
      (exact (hnoEvPv TM.Proc.p1 h1))
      (exact (hnoEvPv TM.Proc.p1 h1))
      (exact (hnoEvPv TM.Proc.p2 h2)))

    ;; 7. False twin: n4_f2 Agreement IS VIOLATED for the .qnt (tlaEvidence = false) too (0 axioms!)
    (a/theorem TM.n4f2_qnt_not_agreement []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2QntBug s))))
      (obtain [s2 hs2] := (TM.reachable_sim_core TM.n4f2Tla TM.n4f2QntBug (Eq.refl TM.n4f2Corr) (Eq.refl TM.stdProposer)
                            Unit.unit TM.forkS8 TM.n4f2_fork_reachable))
      (rcases hs2 with [hr2 [_ [_ [hdec _]]]])
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug)
               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2QntBug s)) Unit.unit s2 hr2))
      (intro hag)
      (have hv01 (= TM.Val TM.Val.v0 TM.Val.v1))
      (have h1 (= TM.Val (TM.State.decision s2 TM.Proc.p1) TM.Val.v0))
      (rw [(Eq.symm hdec)]) (rfl)
      (have h2 (= TM.Val (TM.State.decision s2 TM.Proc.p2) TM.Val.v1))
      (rw [(Eq.symm hdec)]) (rfl)
      (have h1n (Not (= TM.Val (TM.State.decision s2 TM.Proc.p1) TM.Val.nilVal)))
      (rw [h1]) (exact TM.v0_ne_nil)
      (have h2n (Not (= TM.Val (TM.State.decision s2 TM.Proc.p2) TM.Val.nilVal)))
      (rw [h2]) (exact TM.v1_ne_nil)
      (have heq (= TM.Val (TM.State.decision s2 TM.Proc.p1) (TM.State.decision s2 TM.Proc.p2)))
      (exact (hag TM.Proc.p1 TM.Proc.p2 (Or.inl (Eq.refl TM.Proc.p1)) (Or.inr (Eq.refl TM.Proc.p2)) h1n h2n))
      (rw [h1 h2] at heq) (exact heq)
      (cases hv01))])

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(def all-theorems
  "The top-level kernel-checked Tendermint induction and refutation theorems."
  ["TM.n4f2_no_nil_quorum"
   "TM.n4f2_qnt_qntInv_inductive"
   "TM.typedInv_inductive"
   "TM.n4f1_agreement"
   "TM.n4f1_validity"
   "TM.n4f2_accountability"
   "TM.n4f2_qnt_accountability"
   "TM.n4f1_qnt_agreement"
   "TM.n4f1_qnt_validity"
   "TM.n4f2_not_agreement"
   "TM.n4f2_qnt_not_agreement"
   "TM.qnt_bug_breaks_ev_sub_msgs"
   "TM.qnt_bug_breaks_ev_polka"])

(defn check-all!
  "Admit every declaration of this namespace, the kernel checking each: `all-theorems` and
  the lemmas they rest on.  :ok, or a throw."
  []
  (rch/install-library!)
  (when-not (declared? "TM.n4f2_qnt_not_agreement")
    (rch/eval-forms! (vec (concat base-forms inv-forms lemma-forms safety-forms induction-forms sim-forms negative-forms))))
  :ok)
