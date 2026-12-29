(ns writ.spec-demo.quint-tendermint-kernel-proof
  "Unbounded-round (r : Nat) Lean kernel-checked induction for Tendermint n4_f1 Agreement
  (lock lemma) and n4_f2 Accountability (full evidence state + arbitrary subset draws under
  TLA+ evidence updates), plus kernel-checked negative refutations (n4_f2 Agreement violation
  and the .qnt's buggy OnQuorumOfNilPrevotes / OnRoundCatchup evidence updates).

  Built directly over writ.lean.reachable's Writ.RTS transition systems and verified by
  Lean's kernel on Lean's standard axioms only (no sorryAx, no custom axioms)."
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

    ;; Initial states: every correct process starts at round 0, step propose, no decision/lock,
    ;; no prevotes/precommits; faulty processes may have arbitrary initial messages; evidence empty.
    (a/defn TM.Init [inst :- TM.Inst, s :- TM.State] Prop
      (And (forall [p :- TM.Proc]
             (=> (TM.Inst.corr inst p)
                 (And (= Nat (TM.State.round s p) 0)
                      (And (= TM.Step (TM.State.step s p) TM.Step.propose)
                           (And (= TM.Val (TM.State.decision s p) TM.Val.nilVal)
                                (And (= TM.Val (TM.State.lockedVal s p) TM.Val.nilVal)
                                     (And (= TM.ROpt (TM.State.lockedRound s p) TM.ROpt.none)
                                          (And (forall [r :- Nat, v :- TM.Val] (Not (TM.State.msgsPrevote s r p v)))
                                               (forall [r :- Nat, v :- TM.Val] (Not (TM.State.msgsPrecommit s r p v)))))))))))
           (And (forall [r :- Nat, p :- TM.Proc, v :- TM.Val] (Not (TM.State.evPrevote s r p v)))
                (forall [r :- Nat, p :- TM.Proc, v :- TM.Val] (Not (TM.State.evPrecommit s r p v))))))

    ;; Helper: lockedRound p <= vr (none is -1 <= vr; some lr requires lr <= vr)
    (a/defn TM.ROptLe [ro :- TM.ROpt, vr :- Nat] Prop
      (forall [lr :- Nat] (=> (= TM.ROpt ro (TM.ROpt.some lr)) (<= lr vr))))

    ;; All 10 Tendermint actions (with UponProposalInPrevoteOrCommitAndPrevote split into its
    ;; prevote-branch and precommit-branch constructors, and arbitrary subset draws for evidence)
    (a/inductive TM.StepRel [inst TM.Inst] :in Prop :indices [s TM.State s' TM.State]
      ;; 1. InsertProposal
      (insertProposal [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val]
        [hc (TM.Inst.corr inst p)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hp (= TM.Proc (TM.Inst.proposer inst (TM.State.round s p)) p)]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstep (= (=> TM.Proc TM.Step) (TM.State.step s') (TM.State.step s))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 2. UponProposalInPropose
      (uponProposalInPropose [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [mid TM.Val]
        [hc (TM.Inst.corr inst p)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hprop (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v TM.ROpt.none)]
        [hmid (Or (And (= TM.Val mid v)
                       (And (TM.Valid v)
                            (Or (= TM.ROpt (TM.State.lockedRound s p) TM.ROpt.none)
                                (= TM.Val (TM.State.lockedVal s p) v))))
                  (= TM.Val mid TM.Val.nilVal))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.prevote)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hpv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (=> (TM.State.msgsPrevote s' r q w)
                   (Or (TM.State.msgsPrevote s r q w)
                       (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w mid))))))]
        [hpvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                  (=> (TM.State.msgsPrevote s r q w) (TM.State.msgsPrevote s' r q w)))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 3. UponProposalInProposeAndPrevote
      (uponProposalInProposeAndPrevote [s TM.State] [s' TM.State] [p TM.Proc] [v TM.Val] [vr Nat] [mid TM.Val]
        [hc (TM.Inst.corr inst p)]
        [hs (= TM.Step (TM.State.step s p) TM.Step.propose)]
        [hvr (< vr (TM.State.round s p))]
        [hprop (TM.State.msgsPropose s (TM.State.round s p) (TM.Inst.proposer inst (TM.State.round s p)) v (TM.ROpt.some vr))]
        [hpolka (TM.Polka (TM.State.msgsPrevote s) vr v)]
        [hmid (Or (And (= TM.Val mid v)
                       (And (TM.Valid v)
                            (Or (TM.ROptLe (TM.State.lockedRound s p) vr)
                                (= TM.Val (TM.State.lockedVal s p) v))))
                  (= TM.Val mid TM.Val.nilVal))]
        [hround (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s))]
        [hstepP (= TM.Step (TM.State.step s' p) TM.Step.prevote)]
        [hstepO (forall [q :- TM.Proc] (=> (Not (= TM.Proc q p)) (= TM.Step (TM.State.step s' q) (TM.State.step s q))))]
        [hdec (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s))]
        [hlv (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s))]
        [hlr (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s))]
        [hpv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (=> (TM.State.msgsPrevote s' r q w)
                   (Or (TM.State.msgsPrevote s r q w)
                       (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w mid))))))]
        [hpvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                  (=> (TM.State.msgsPrevote s r q w) (TM.State.msgsPrevote s' r q w)))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hepvAdd (forall [q :- TM.Proc] (=> (TM.State.msgsPrevote s vr q v) (TM.State.evPrevote s' vr q v)))]
        [hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w)))]
        [hepvSub (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s' r q w)
                       (Or (TM.State.evPrevote s r q w) (And (= Nat r vr) (And (= TM.Val w v) (TM.State.msgsPrevote s vr q v))))))]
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (=> (TM.State.msgsPrecommit s' r q w)
                   (Or (TM.State.msgsPrecommit s r q w)
                       (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal))))))]
        [hpcOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                  (=> (TM.State.msgsPrecommit s r q w) (TM.State.msgsPrecommit s' r q w)))]
        [hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w)))]
        [hepvUpper (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                     (=> (TM.State.evPrevote s' r q w)
                         (Or (TM.State.evPrevote s r q w) (And (= Nat r (TM.State.round s p)) (ev q w)))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 5a. UponProposalInPrevoteOrCommitAndPrevote (step = prevote: locks and precommits v)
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (=> (TM.State.msgsPrecommit s' r q w)
                   (Or (TM.State.msgsPrecommit s r q w)
                       (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w v))))))]
        [hpcOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                  (=> (TM.State.msgsPrecommit s r q w) (TM.State.msgsPrecommit s' r q w)))]
        [hepvAdd (forall [q :- TM.Proc] (=> (TM.State.msgsPrevote s (TM.State.round s p) q v) (TM.State.evPrevote s' (TM.State.round s p) q v)))]
        [hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w)))]
        [hepvSub (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s' r q w)
                       (Or (TM.State.evPrevote s r q w) (And (= Nat r (TM.State.round s p)) (And (= TM.Val w v) (TM.State.msgsPrevote s (TM.State.round s p) q v))))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 5b. UponProposalInPrevoteOrCommitAndPrevote (step = precommit: validVal/evPrevote only)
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w)))]
        [hepvSub (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrevote s' r q w)
                       (Or (TM.State.evPrevote s r q w) (And (= Nat r (TM.State.round s p)) (And (= TM.Val w v) (TM.State.msgsPrevote s (TM.State.round s p) q v))))))]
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepcOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrecommit s r q w) (TM.State.evPrecommit s' r q w)))]
        [hepcUpper (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                     (=> (TM.State.evPrecommit s' r q w)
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
        [hepv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrevote s') (TM.State.evPrevote s))]
        [hepcAdd (forall [q :- TM.Proc] (=> (TM.State.msgsPrecommit s r q v) (TM.State.evPrecommit s' r q v)))]
        [hepcOld (forall [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrecommit s r0 q w) (TM.State.evPrecommit s' r0 q w)))]
        [hepcSub (forall [r0 :- Nat, q :- TM.Proc, w :- TM.Val]
                   (=> (TM.State.evPrecommit s' r0 q w)
                       (Or (TM.State.evPrecommit s r0 q w) (And (= Nat r0 r) (And (= TM.Val w v) (TM.State.msgsPrecommit s r q v))))))]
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
        [hpv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (=> (TM.State.msgsPrevote s' r q w)
                   (Or (TM.State.msgsPrevote s r q w)
                       (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal))))))]
        [hpvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                  (=> (TM.State.msgsPrevote s r q w) (TM.State.msgsPrevote s' r q w)))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
               (=> (TM.State.msgsPrecommit s' r q w)
                   (Or (TM.State.msgsPrecommit s r q w)
                       (And (= Nat r (TM.State.round s p)) (And (= TM.Proc q p) (= TM.Val w TM.Val.nilVal))))))]
        [hpcOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                  (=> (TM.State.msgsPrecommit s r q w) (TM.State.msgsPrecommit s' r q w)))]
        [hepv (forall [r :- Nat, q :- TM.Proc, w :- TM.Val]
                (Iff (TM.State.evPrevote s' r q w)
                     (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal)))
                         (match (TM.Inst.tlaEvidence inst)
                           Bool.true (TM.State.evPrevote s r q w)
                           Bool.false (TM.State.evPrecommit s r q w)))))]
        [hepc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s))]
        :where [s s'])
      ;; 10. OnRoundCatchup (arbitrary subsets evPr, evPv, evPc; TLA+ vs .qnt evidence update)
      (onRoundCatchup [s TM.State] [s' TM.State] [p TM.Proc] [r' Nat]
        [evPr (=> TM.Proc TM.Val TM.ROpt Prop)]
        [evPv (=> TM.Proc TM.Val Prop)]
        [evPc (=> TM.Proc TM.Val Prop)]
        [hc (TM.Inst.corr inst p)]
        [hnd (Not (= TM.Step (TM.State.step s p) TM.Step.decided))]
        [hgt (< (TM.State.round s p) r')]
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
        [hpv (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s))]
        [hpc (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s))]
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
      (Or (Exists (fn [r :- Nat] (Exists (fn [v1 :- TM.Val] (Exists (fn [v2 :- TM.Val]
            (And (Not (= TM.Val v1 v2)) (And (TM.State.evPrevote s r p v1) (TM.State.evPrevote s r p v2)))))))))
          (Exists (fn [r :- Nat] (Exists (fn [v1 :- TM.Val] (Exists (fn [v2 :- TM.Val]
            (And (Not (= TM.Val v1 v2)) (And (TM.State.evPrecommit s r p v1) (TM.State.evPrecommit s r p v2)))))))))))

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
                          (And (TM.DecisionInv inst s) (TM.EvSubMsgs s)))))))])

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
      (cases h1))])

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
      (apply Or.inl) (apply Or.inl) (refine' (Exists.intro r1 _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
      (exact (And.intro hne (And.left h34)))
      (apply Or.inl) (apply Or.inl) (refine' (Exists.intro r1 _)) (refine' (Exists.intro v1 _)) (refine' (Exists.intro v2 _))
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
                hinv (And.left hd2) (And.left hd1) hne2 hle2 hr2 hr1)))])

;; ── Inductive preservation of TypedInv (Init + all 10 Tendermint actions) ────────────────

(def ^:private induction-forms
  '[;; Base case: Init implies TypedInv for every instance
    (a/theorem TM.typedInv_init
      [inst :- TM.Inst, s :- TM.State, hinit :- (TM.Init inst s)]
      (TM.TypedInv inst s)
      (rcases hinit with [hcorr [hepv hepc]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ _))))))
      ;; 1. NoFuture
      (intro p hc)
      (rcases (hcorr p hc) with [_ [_ [_ [_ [_ [hpv hpc]]]]]])
      (refine' (And.intro _ (And.intro _ _)))
      (intro r v _) (exact (And.intro (hpv r v) (hpc r v)))
      (intro v _) (exact (And.intro (hpv (TM.State.round s p) v) (hpc (TM.State.round s p) v)))
      (intro v _) (exact (hpc (TM.State.round s p) v))
      ;; 2. NoCorrEquiv
      (intro p hc)
      (rcases (hcorr p hc) with [_ [_ [_ [_ [_ [hpv hpc]]]]]])
      (refine' (And.intro _ _))
      (intro r v1 v2 h1 _) (exact (False.elim (hpv r v1 h1)))
      (intro r v1 v2 h1 _) (exact (False.elim (hpc r v1 h1)))
      ;; 3. LockInv
      (intro p hc)
      (rcases (hcorr p hc) with [_ [_ [_ [hlv [hlr [_ hpc]]]]]])
      (refine' (And.intro _ (And.intro _ _)))
      (intro _) (exact hlv)
      (intro lr hlrSome) (rw [hlr] at hlrSome) (cases hlrSome)
      (intro r1 v1 _ hpc1) (exact (False.elim (hpc r1 v1 hpc1)))
      ;; 4. LockHistory
      (intro p hc r1 r2 v1 v2 _ _ _ _ hpc1 _)
      (rcases (hcorr p hc) with [_ [_ [_ [_ [_ [_ hpc]]]]]])
      (exact (False.elim (hpc r1 v1 hpc1)))
      ;; 5. DecisionInv
      (intro p hc hne)
      (rcases (hcorr p hc) with [_ [_ [hdec _]]])
      (exact (False.elim (hne hdec)))
      ;; 6. EvSubMsgs
      (refine' (And.intro _ _))
      (intro r p v h) (exact (False.elim (hepv r p v h)))
      (intro r p v h) (exact (False.elim (hepc r p v h))))

    ;; Shared lemma A: pure evidence growth (state + msgsPrevote/msgsPrecommit unchanged)
    (a/theorem TM.typedInv_ev_mono
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State,
       hinv :- (TM.TypedInv inst s),
       hround :- (= (=> TM.Proc Nat) (TM.State.round s') (TM.State.round s)),
       hstep :- (= (=> TM.Proc TM.Step) (TM.State.step s') (TM.State.step s)),
       hdec :- (= (=> TM.Proc TM.Val) (TM.State.decision s') (TM.State.decision s)),
       hlv :- (= (=> TM.Proc TM.Val) (TM.State.lockedVal s') (TM.State.lockedVal s)),
       hlr :- (= (=> TM.Proc TM.ROpt) (TM.State.lockedRound s') (TM.State.lockedRound s)),
       hpv :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrevote s') (TM.State.msgsPrevote s)),
       hpc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s)),
       hepvOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))),
       hepcOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrecommit s r q w) (TM.State.evPrecommit s' r q w))),
       hevSub' :- (TM.EvSubMsgs s')]
      (TM.TypedInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hevSub'))))))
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
      ;; DecisionInv
      (intro p hc hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci p hc hne) with [hv hex])
      (obtain [r hr] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.State.evPrecommit s) (TM.State.evPrecommit s') r (TM.State.decision s p) (fn [q :- TM.Proc] (hepcOld r q (TM.State.decision s p))) hr)))

    ;; Shared lemma B: prevote broadcast from step = propose -> prevote
    ;; Covers UponProposalInPropose, UponProposalInProposeAndPrevote, and OnTimeoutPropose.
    (a/theorem TM.typedInv_prevote_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State, p :- TM.Proc, mid :- TM.Val,
       hinv :- (TM.TypedInv inst s),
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
       hevSub' :- (TM.EvSubMsgs s'),
       hnewHist :- (forall [r1 :- Nat, v1 :- TM.Val]
                     (=> (TM.Valid v1) (TM.Valid mid) (Not (= TM.Val v1 mid)) (< r1 (TM.State.round s p))
                         (TM.State.msgsPrecommit s r1 p v1)
                         (Exists (fn [r :- Nat] (And (<= r1 r) (And (< r (TM.State.round s p)) (TM.Polka (TM.State.evPrevote s') r mid)))))))]
      (TM.TypedInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hevSub'))))))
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
      ;; 5. DecisionInv
      (intro q hcq hne) (rw [hdec hepc]) (rw [hdec] at hne)
      (exact (hdeci q hcq hne)))

    ;; Shared lemma C: nil precommit broadcast from step = prevote -> precommit
    ;; Covers UponQuorumOfPrevotesAny and OnQuorumOfNilPrevotes (when tlaEvidence = true).
    (a/theorem TM.typedInv_nil_precommit_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State, p :- TM.Proc,
       hinv :- (TM.TypedInv inst s),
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
       hepvOld :- (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))),
       hepc :- (= (=> Nat TM.Proc TM.Val Prop) (TM.State.evPrecommit s') (TM.State.evPrecommit s)),
       hevSub' :- (TM.EvSubMsgs s')]
      (TM.TypedInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hevSub'))))))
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
      ;; 5. DecisionInv
      (intro q hcq hne) (rw [hdec hepc]) (rw [hdec] at hne)
      (exact (hdeci q hcq hne)))

    ;; Shared lemma D: round advance (StartRound to r' > round p, step' p = propose)
    ;; Covers UponQuorumOfPrecommitsAny and OnRoundCatchup (when tlaEvidence = true).
    (a/theorem TM.typedInv_advance_round_step
      [inst :- TM.Inst, s :- TM.State, s' :- TM.State, p :- TM.Proc, r' :- Nat,
       hinv :- (TM.TypedInv inst s),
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
       hevSub' :- (TM.EvSubMsgs s')]
      (TM.TypedInv inst s')
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci _]]]]])
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hevSub'))))))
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
      ;; 5. DecisionInv
      (intro q hcq hne) (rw [hdec]) (rw [hdec] at hne)
      (rcases (hdeci q hcq hne) with [hv hex])
      (obtain [r hr] := hex)
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.State.evPrecommit s) (TM.State.evPrecommit s') r (TM.State.decision s q) (fn [x :- TM.Proc] (hepcOld r x (TM.State.decision s q))) hr)))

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

    ;; Inductive step: ALL 11 constructors of TM.StepRel preserve TM.TypedInv when tlaEvidence = true
    (a/theorem TM.typedInv_step
      [inst :- TM.Inst, htla :- (= Bool (TM.Inst.tlaEvidence inst) Bool.true),
       s :- TM.State, s' :- TM.State,
       hinv :- (TM.TypedInv inst s), htr :- (TM.StepRel inst s s')]
      (TM.TypedInv inst s')
      (cases htr)
      ;; 1. InsertProposal
      (rename_i p v hc hs hp hround hstep hdec hlv hlr hpv hpc hepv hepc)
      (have hev' (TM.EvSubMsgs s'))
      (rcases hinv with [_ [_ [_ [_ [_ hev]]]]]) (unfold TM.EvSubMsgs) (rw [hpv hpc hepv hepc]) (exact hev)
      (exact (TM.typedInv_ev_mono inst s s' hinv hround hstep hdec hlv hlr hpv hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc)
               hev'))
      ;; 2. UponProposalInPropose
      (rename_i p v mid hc hs hprop hmid hround hstepP hstepO hdec hlv hlr hpv hpvOld hpc hepv hepc)
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (unfold TM.EvSubMsgs) (rw [hpc hepv hepc])
      (exact (And.intro (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrevote s r q w)] (hpvOld r q w (he1 r q w h))) he2))
      (apply (TM.typedInv_prevote_step inst s s' p mid hinv hc hs hround hstepP hstepO hdec hlv hlr hpv hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               hepc hev'))
      (intro r1 v1 hv1 hvmid hne hlt hpc1)
      (rcases hmid with (or [hmidv [_ hlockCond]] hmidNil))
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
      (rename_i p v vr mid hc hs hvr hprop hpolka hmid hround hstepP hstepO hdec hlv hlr hpv hpvOld hpc hepvAdd hepvOld hepvSub hepc)
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (refine' (And.intro _ (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrecommit s' r q w)]
                              (TM.map_eq_imp (TM.State.msgsPrecommit s') (TM.State.msgsPrecommit s) hpc r q w
                                (he2 r q w (TM.map_eq_imp_rev (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc r q w h))))))
      (intro r q w h)
      (rcases (hepvSub r q w h) with (or ho [hrr [hww hmpv]]))
      (exact (hpvOld r q w (he1 r q w ho)))
      (subst hrr) (subst hww) (exact (hpvOld r q w hmpv))
      (apply (TM.typedInv_prevote_step inst s s' p mid hinv hc hs hround hstepP hstepO hdec hlv hlr hpv hpc hepvOld hepc hev'))
      (intro r1 v1 hv1 hvmid hne hlt hpc1)
      (rcases hmid with (or [hmidv [_ hlockCond]] hmidNil))
      (have hlockP (TM.LockInv inst s)) (exact (And.left (And.right (And.right hinv))))
      (rcases (hlockP p hc) with [_ [hsome hpcL]])
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hpc1))
      (rcases hlr1 with [hlrEq [hr1le [hveq _]]])
      (rcases hlockCond with (or hlrLe hveqMid))
      (have hlrVr (<= lr vr)) (exact (hlrLe lr hlrEq))
      (refine' (Exists.intro vr _))
      (refine' (And.intro _ (And.intro hvr _)))
      (omega)
      (rw [hmidv]) (exact (TM.polka_mono (TM.State.msgsPrevote s) (TM.State.evPrevote s') vr v hepvAdd hpolka))
      (have hlrGt (< r1 lr))
      (rcases (Classical.em (= Nat lr r1)) with (or hlreq hlrne))
      (apply TM.absurd) (exact (hne (Eq.trans (Eq.symm (hveq hlreq)) (Eq.trans hveqMid (Eq.symm hmidv)))))
      (omega)
      (rcases (hsome lr hlrEq) with [_ [hstLt [_ hpolkaLr]]])
      (refine' (Exists.intro lr _))
      (refine' (And.intro _ (And.intro (hstLt (Or.inl hs)) _)))
      (omega)
      (rw [hmidv]) (rw [(Eq.symm hveqMid)])
      (exact (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') lr (TM.State.lockedVal s p) (fn [x :- TM.Proc] (hepvOld lr x (TM.State.lockedVal s p))) hpolkaLr))
      (subst hmidNil) (exact (False.elim (TM.not_valid_nilVal hvmid)))
      ;; 4. UponQuorumOfPrevotesAny
      (rename_i p ev hc hs hevSub hq hround hstepP hstepO hdec hlv hlr hpv hpc hpcOld hepvOld hepvUpper hepc)
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (refine' (And.intro _ _))
      (intro r q w h) (rw [hpv])
      (rcases (hepvUpper r q w h) with (or ho [hrr hevw]))
      (exact (he1 r q w ho))
      (subst hrr) (exact (hevSub q w hevw))
      (intro r q w h) (rw [hepc] at h) (exact (hpcOld r q w (he2 r q w h)))
      (exact (TM.typedInv_nil_precommit_step inst s s' p hinv hc hs hround hstepP hstepO hdec hlv hlr hpv hpc hepvOld hepc hev'))
      ;; 5a. UponProposalInPrevoteLock
      (rename_i p v vr hc hv hs hprop hpolka hround hstepP hstepO hdec hlvP hlvO hlrP hlrO hpv hpc hpcOld hepvAdd hepvOld hepvSub hepc)
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci [he1 he2]]]]]])
      (have hev' (TM.EvSubMsgs s'))
      (refine' (And.intro _ _))
      (intro r q w h) (rw [hpv])
      (rcases (hepvSub r q w h) with (or ho [hrr [hww hmpv]]))
      (exact (he1 r q w ho))
      (subst hrr) (subst hww) (exact hmpv)
      (intro r q w h) (rw [hepc] at h) (exact (hpcOld r q w (he2 r q w h)))
      (have hpolkaEv' (TM.Polka (TM.State.evPrevote s') (TM.State.round s p) v))
      (exact (TM.polka_mono (TM.State.msgsPrevote s) (TM.State.evPrevote s') (TM.State.round s p) v hepvAdd hpolka))
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hev'))))))
      ;; NoFuture
      (intro q hcq) (rw [hround hpv])
      (refine' (And.intro _ (And.intro _ _)))
      (intro r w hgt)
      (refine' (And.intro (And.left ((And.left (hnf q hcq)) r w hgt)) _))
      (intro hpc') (rcases (hpc r q w hpc') with (or ho [hrr [hqeq _]]))
      (exact ((And.right ((And.left (hnf q hcq)) r w hgt)) ho))
      (subst hqeq) (omega)
      (intro w hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.propose)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (refine' (And.intro (And.left ((And.left (And.right (hnf q hcq))) w hstS)) _))
      (intro hpc') (rcases (hpc (TM.State.round s q) q w hpc') with (or ho [_ [hqeq _]]))
      (exact ((And.right ((And.left (And.right (hnf q hcq))) w hstS)) ho))
      (exact (hqp hqeq))
      (intro w hst)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hstepP] at hst) (cases hst)
      (have hstS (= TM.Step (TM.State.step s q) TM.Step.prevote)) (rw [(hstepO q hqp)] at hst) (exact hst)
      (intro hpc') (rcases (hpc (TM.State.round s q) q w hpc') with (or ho [_ [hqeq _]]))
      (exact ((And.right (And.right (hnf q hcq))) w hstS ho))
      (exact (hqp hqeq))
      ;; NoCorrEquiv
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
      (rcases (hpc r1 q v1 hpc1) with (or hold [hr1 [_ hv1eq]]))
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
      (rcases (hpc r1 q v1 hpc1) with (or hold [_ [hqeq _]]))
      (obtain [lr hlr1] := (hpcL r1 v1 hv1 hold))
      (rcases hlr1 with [hlrEq [hrle [hveq hpolkaR1]]])
      (refine' (Exists.intro lr _))
      (exact (And.intro hlrEq (And.intro hrle (And.intro hveq (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r1 v1 (fn [x :- TM.Proc] (hepvOld r1 x v1)) hpolkaR1)))))
      (exact (False.elim (hqp hqeq)))
      ;; LockHistory
      (intro q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hpc1 hpv2)
      (rw [hpv] at hpv2)
      (rcases (hpc r1 q v1 hpc1) with (or hold [hr1 [hqeq _]]))
      (obtain [r hr] := (hhist q hcq r1 r2 v1 v2 hv1 hv2 hne hlt hold hpv2))
      (rcases hr with [h1 [h2 hpolkaR]])
      (refine' (Exists.intro r _))
      (exact (And.intro h1 (And.intro h2 (TM.polka_mono (TM.State.evPrevote s) (TM.State.evPrevote s') r v2 (fn [x :- TM.Proc] (hepvOld r x v2)) hpolkaR))))
      (subst hqeq) (subst hr1)
      (exact (False.elim ((And.left ((And.left (hnf q hc)) r2 v2 hlt)) hpv2)))
      ;; DecisionInv
      (intro q hcq hne) (rw [hdec hepc]) (rw [hdec] at hne)
      (exact (hdeci q hcq hne))
      ;; 5b. UponProposalInCommitValid
      (rename_i p v vr hc hv hs hprop hpolka hround hstep hdec hlv hlr hpv hpc hepvOld hepvSub hepc)
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (refine' (And.intro _ _))
      (intro r q w h) (rw [hpv])
      (rcases (hepvSub r q w h) with (or ho [hrr [hww hmpv]]))
      (exact (he1 r q w ho))
      (subst hrr) (subst hww) (exact hmpv)
      (intro r q w h) (rw [hpc]) (rw [hepc] at h) (exact (he2 r q w h))
      (exact (TM.typedInv_ev_mono inst s s' hinv hround hstep hdec hlv hlr hpv hpc hepvOld
               (TM.map_eq_imp (TM.State.evPrecommit s') (TM.State.evPrecommit s) hepc)
               hev'))
      ;; 6. UponQuorumOfPrecommitsAny
      (rename_i p ev hc hnd hevSub hq hroundP hroundO hstepP hstepO hdec hlv hlr hpv hpc hepv hepcOld hepcUpper)
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (refine' (And.intro _ _))
      (intro r q w h) (rw [hpv]) (rw [hepv] at h) (exact (he1 r q w h))
      (intro r q w h) (rw [hpc])
      (rcases (hepcUpper r q w h) with (or ho [hrr hevw]))
      (exact (he2 r q w ho))
      (subst hrr) (exact (hevSub q w hevw))
      (have hlt (< (TM.State.round s p) (+ (TM.State.round s p) 1))) (omega)
      (exact (TM.typedInv_advance_round_step inst s s' p (+ (TM.State.round s p) 1) hinv hc hlt hroundP hroundO hstepP hstepO hdec hlv hlr hpv hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               hepcOld hev'))
      ;; 7. UponProposalInPrecommitNoDecision
      (rename_i p v r vr hc hv hnd hprop hquorum hround hstepP hstepO hdecP hdecO hlv hlr hpv hpc hepv hepcAdd hepcOld hepcSub)
      (rcases hinv with [hnf [heq [hlock [hhist [hdeci [he1 he2]]]]]])
      (have hev' (TM.EvSubMsgs s'))
      (refine' (And.intro _ _))
      (intro r0 q w h) (rw [hpv]) (rw [hepv] at h) (exact (he1 r0 q w h))
      (intro r0 q w h) (rw [hpc])
      (rcases (hepcSub r0 q w h) with (or ho [hrr [hww hmpc]]))
      (exact (he2 r0 q w ho))
      (subst hrr) (subst hww) (exact hmpc)
      (refine' (And.intro _ (And.intro _ (And.intro _ (And.intro _ (And.intro _ hev'))))))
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
      ;; DecisionInv
      (intro q hcq hne)
      (by_cases hqp :- (= TM.Proc q p))
      (subst hqp) (rw [hdecP])
      (refine' (And.intro hv _))
      (refine' (Exists.intro r _))
      (exact (TM.polka_mono (TM.State.msgsPrecommit s) (TM.State.evPrecommit s') r v hepcAdd hquorum))
      (rw [(hdecO q hqp)]) (rw [(hdecO q hqp)] at hne)
      (rcases (hdeci q hcq hne) with [hv0 hex])
      (obtain [r0 hr0] := hex)
      (refine' (And.intro hv0 _))
      (refine' (Exists.intro r0 _))
      (exact (TM.polka_mono (TM.State.evPrecommit s) (TM.State.evPrecommit s') r0 (TM.State.decision s q) (fn [x :- TM.Proc] (hepcOld r0 x (TM.State.decision s q))) hr0))
      ;; 8. OnTimeoutPropose
      (rename_i p hc hs hnp hround hstepP hstepO hdec hlv hlr hpv hpvOld hpc hepv hepc)
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (unfold TM.EvSubMsgs) (rw [hpc hepv hepc])
      (exact (And.intro (fn [r :- Nat, q :- TM.Proc, w :- TM.Val, h :- (TM.State.evPrevote s r q w)] (hpvOld r q w (he1 r q w h))) he2))
      (apply (TM.typedInv_prevote_step inst s s' p TM.Val.nilVal hinv hc hs hround hstepP hstepO hdec hlv hlr hpv hpc
               (TM.map_eq_imp (TM.State.evPrevote s') (TM.State.evPrevote s) hepv)
               hepc hev'))
      (intro r1 v1 _ hvnil _ _ _) (exact (False.elim (TM.not_valid_nilVal hvnil)))
      ;; 9. OnQuorumOfNilPrevotes (uses htla : tlaEvidence = true!)
      (rename_i p hc hs hpolka hround hstepP hstepO hdec hlv hlr hpv hpc hpcOld hepv hepc)
      (have hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))))
      (intro r q w h) (have hiff (Iff (TM.State.evPrevote s' r q w) (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal))) (TM.State.evPrevote s r q w))))
      (have h0 (Iff (TM.State.evPrevote s' r q w) (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal))) (match (TM.Inst.tlaEvidence inst) Bool.true (TM.State.evPrevote s r q w) Bool.false (TM.State.evPrecommit s r q w)))))
      (exact (hepv r q w)) (rw [htla] at h0) (exact h0)
      (exact (Iff.mpr hiff (Or.inr h)))
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (refine' (And.intro _ _))
      (intro r q w h) (rw [hpv])
      (have h0 (Iff (TM.State.evPrevote s' r q w) (Or (And (= Nat r (TM.State.round s p)) (And (= TM.Val w TM.Val.nilVal) (TM.State.msgsPrevote s (TM.State.round s p) q TM.Val.nilVal))) (match (TM.Inst.tlaEvidence inst) Bool.true (TM.State.evPrevote s r q w) Bool.false (TM.State.evPrecommit s r q w)))))
      (exact (hepv r q w)) (rw [htla] at h0)
      (rcases (Iff.mp h0 h) with (or [hrr [hww hmpv]] ho))
      (subst hrr) (subst hww) (exact hmpv)
      (exact (he1 r q w ho))
      (intro r q w h) (rw [hepc] at h) (exact (hpcOld r q w (he2 r q w h)))
      (exact (TM.typedInv_nil_precommit_step inst s s' p hinv hc hs hround hstepP hstepO hdec hlv hlr hpv hpc hepvOld hepc hev'))
      ;; 10. OnRoundCatchup (uses htla : tlaEvidence = true!)
      (rename_i p r' evPr evPv evPc hc hnd hgt hevPvSub hevPcSub ht1 hroundP hroundO hstepP hstepO hdec hlv hlr hpv hpc hepv hepc)
      (have hepvOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrevote s r q w) (TM.State.evPrevote s' r q w))))
      (intro r q w h) (exact (Iff.mpr (hepv r q w) (Or.inl h)))
      (have hepcOld (forall [r :- Nat, q :- TM.Proc, w :- TM.Val] (=> (TM.State.evPrecommit s r q w) (TM.State.evPrecommit s' r q w))))
      (intro r q w h) (exact (Iff.mpr (hepc r q w) (Or.inl h)))
      (have hev' (TM.EvSubMsgs s'))
      (rcases (And.right (And.right (And.right (And.right (And.right hinv))))) with [he1 he2])
      (refine' (And.intro _ _))
      (intro r q w h) (rw [hpv])
      (rcases (Iff.mp (hepv r q w) h) with (or ho [hrr hevw]))
      (exact (he1 r q w ho))
      (subst hrr) (exact (hevPvSub q w hevw))
      (intro r q w h) (rw [hpc])
      (have h0 (Iff (TM.State.evPrecommit s' r q w) (Or (TM.State.evPrecommit s r q w) (And (= Nat r r') (match (TM.Inst.tlaEvidence inst) Bool.true (evPc q w) Bool.false (evPv q w))))))
      (exact (hepc r q w)) (rw [htla] at h0)
      (rcases (Iff.mp h0 h) with (or ho [hrr hevw]))
      (exact (he2 r q w ho))
      (subst hrr) (exact (hevPcSub q w hevw))
      (exact (TM.typedInv_advance_round_step inst s s' p r' hinv hc hgt hroundP hroundO hstepP hstepO hdec hlv hlr hpv hpc hepvOld hepcOld hev')))

    ;; Inductive invariant theorem over Writ.RTS for any TLA+ instance
    (a/theorem TM.typedInv_inductive
      [inst :- TM.Inst, htla :- (= Bool (TM.Inst.tlaEvidence inst) Bool.true)]
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst) (fn [_ :- Unit, s :- TM.State] (TM.TypedInv inst s)))
      (exact (Writ.RTS.invariant_of_inductive Unit TM.State Unit (TM.rts inst)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv inst s))
               (fn [_ :- Unit, s :- TM.State, _ :- True, hinit :- (TM.Init inst s)] (TM.typedInv_init inst s hinit))
               (fn [_ :- Unit, s :- TM.State, _ :- Unit, s' :- TM.State, _ :- True, hinv :- (TM.TypedInv inst s), htr :- (TM.StepRel inst s s')]
                 (TM.typedInv_step inst htla s s' hinv htr)))))

    ;; ── TOP-LEVEL KERNEL THEOREMS ───────────────────────────────────────────────────────

    ;; 1. Unbounded-round n4_f1 Agreement
    (a/theorem TM.n4f1_agreement []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1) (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f1)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f1 s))
               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1 s))
               (TM.typedInv_inductive TM.n4f1 (Eq.refl Bool.true))
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.TypedInv TM.n4f1 s)] (TM.typedInv_implies_n4f1_agreement s hinv)))))

    ;; 2. Unbounded-round n4_f1 Validity
    (a/theorem TM.n4f1_validity []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1) (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f1)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f1 s))
               (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1 s))
               (TM.typedInv_inductive TM.n4f1 (Eq.refl Bool.true))
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.TypedInv TM.n4f1 s)] (TM.typedInv_implies_validity TM.n4f1 s hinv)))))

    ;; 3. Unbounded-round n4_f2 Accountability (full evidence state + arbitrary subset draws!)
    (a/theorem TM.n4f2_accountability []
      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla) (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s)))
      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f2Tla)
               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f2Tla s))
               (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s))
               (TM.typedInv_inductive TM.n4f2Tla (Eq.refl Bool.true))
               (fn [_ :- Unit, s :- TM.State, hinv :- (TM.TypedInv TM.n4f2Tla s)] (TM.typedInv_implies_n4f2_accountability s hinv)))))])

;; ── Negative kernel refutations (Writ.RTS.not_invariant_of_reachable) ───────────────────

(def ^:private negative-forms
  '[;; Helper witnesses pinning `inst` for implicit parameter unification on TM.StepRel constructors
    (a/theorem TM.corr_n4f2_p1 [] (TM.Inst.corr TM.n4f2Tla TM.Proc.p1) (exact (Or.inl (Eq.refl TM.Proc.p1))))
    (a/theorem TM.corr_n4f2_p2 [] (TM.Inst.corr TM.n4f2Tla TM.Proc.p2) (exact (Or.inr (Eq.refl TM.Proc.p2))))
    (a/theorem TM.corr_n4f2qnt_p1 [] (TM.Inst.corr TM.n4f2QntBug TM.Proc.p1) (exact (Or.inl (Eq.refl TM.Proc.p1))))
    (a/theorem TM.corr_n4f1qnt_p1 [] (TM.Inst.corr TM.n4f1QntBug TM.Proc.p1) (exact (Or.inl (Eq.refl TM.Proc.p1))))
    (a/theorem TM.corr_n4f1qnt_p2 [] (TM.Inst.corr TM.n4f1QntBug TM.Proc.p2) (exact (Or.inr (Or.inl (Eq.refl TM.Proc.p2)))))
    (a/theorem TM.corr_n4f1qnt_p3 [] (TM.Inst.corr TM.n4f1QntBug TM.Proc.p3) (exact (Or.inr (Or.inr (Eq.refl TM.Proc.p3)))))

    ;; 4. False twin: n4_f2 Agreement IS VIOLATED (2 faulty processes p3, p4 cause a fork!)
    ;; Reachable 2-step trace from Init:
    ;;   s0: Init where faulty p3, p4 send proposals (v0 and v1) and precommits for BOTH v0 and v1 in round 0,
    ;;       and prevotes for BOTH v0 and v1 in round 0 (arbitrary Byzantine Init draw!).
    ;;   wait: even simpler! In Init, faulty p3 and p4 send proposals for v0 and v1, plus precommits for v0 and v1?
    ;;   Need 3 precommits (quorum!) for v0 and 3 for v1 -> p1 locks+precommits v0, p2 locks+precommits v1!
    ;;   Step 1 (uponProposalInPropose p1 v0): p1 prevotes v0 (quorum {p1, p3, p4} for v0)
    ;;   Step 2 (uponProposalInPrevoteLock p1 v0): p1 locks+precommits v0 (quorum {p1, p3, p4} for v0)
    ;;   Step 3 (uponProposalInPrecommitNoDecision p1 v0): p1 decides v0!
    ;;   Step 4 (uponProposalInPropose p2 v1): p2 prevotes v1 (quorum {p2, p3, p4} for v1)
    ;;   Step 5 (uponProposalInPrevoteLock p2 v1): p2 locks+precommits v1 (quorum {p2, p3, p4} for v1)
    ;;   Step 6 (uponProposalInPrecommitNoDecision p2 v1): p2 decides v1!
    ;;   Now decision p1 = v0 != v1 = decision p2 -> Not (TM.Agreement TM.n4f2Tla s6)!
    (a/defn TM.isFaultyN4F2 [p :- TM.Proc] Prop
      (Or (= TM.Proc p TM.Proc.p3) (= TM.Proc p TM.Proc.p4)))

    (a/defn TM.forkS0 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [_ :- TM.Proc] TM.Step.propose)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (TM.isFaultyN4F2 q) (TM.Valid v))))
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (TM.isFaultyN4F2 q) (TM.Valid v))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.forkS1 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val]
          (Or (And (= Nat r 0) (And (TM.isFaultyN4F2 q) (TM.Valid v)))
              (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p1) (= TM.Val v TM.Val.v0)))))
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (TM.isFaultyN4F2 q) (TM.Valid v))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.forkS2 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.precommit _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Val.v0 _ TM.Val.nilVal))
        (fn [q :- TM.Proc] (match q TM.Proc.p1 (TM.ROpt.some 0) _ TM.ROpt.none))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.forkS1)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val]
          (Or (And (= Nat r 0) (And (TM.isFaultyN4F2 q) (TM.Valid v)))
              (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p1) (= TM.Val v TM.Val.v0)))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (= TM.Val v TM.Val.v0) (TM.State.msgsPrevote TM.forkS1 0 q TM.Val.v0))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.forkS3 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.decided _ TM.Step.propose))
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Val.v0 _ TM.Val.nilVal))
        (TM.State.lockedVal TM.forkS2)
        (TM.State.lockedRound TM.forkS2)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.forkS1)
        (TM.State.msgsPrecommit TM.forkS2)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.forkS2)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (= TM.Val v TM.Val.v0) (TM.State.msgsPrecommit TM.forkS2 0 q TM.Val.v0))))))

    (a/defn TM.forkS4 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.decided TM.Proc.p2 TM.Step.prevote _ TM.Step.propose))
        (TM.State.decision TM.forkS3)
        (TM.State.lockedVal TM.forkS2)
        (TM.State.lockedRound TM.forkS2)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val]
          (Or (TM.State.msgsPrevote TM.forkS1 r q v)
              (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p2) (= TM.Val v TM.Val.v1)))))
        (TM.State.msgsPrecommit TM.forkS2)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.forkS2)
        (TM.State.evPrecommit TM.forkS3)))

    (a/defn TM.forkS5 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.decided TM.Proc.p2 TM.Step.precommit _ TM.Step.propose))
        (TM.State.decision TM.forkS3)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Val.v0 TM.Proc.p2 TM.Val.v1 _ TM.Val.nilVal))
        (fn [q :- TM.Proc] (match q TM.Proc.p1 (TM.ROpt.some 0) TM.Proc.p2 (TM.ROpt.some 0) _ TM.ROpt.none))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.forkS4)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val]
          (Or (TM.State.msgsPrecommit TM.forkS2 r q v)
              (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p2) (= TM.Val v TM.Val.v1)))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val]
          (Or (TM.State.evPrevote TM.forkS2 r q v)
              (And (= Nat r 0) (And (= TM.Val v TM.Val.v1) (TM.State.msgsPrevote TM.forkS4 0 q TM.Val.v1)))))
        (TM.State.evPrecommit TM.forkS3)))

    (a/defn TM.forkS6 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.decided TM.Proc.p2 TM.Step.decided _ TM.Step.propose))
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Val.v0 TM.Proc.p2 TM.Val.v1 _ TM.Val.nilVal))
        (TM.State.lockedVal TM.forkS5)
        (TM.State.lockedRound TM.forkS5)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.forkS4)
        (TM.State.msgsPrecommit TM.forkS5)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.forkS5)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val]
          (Or (TM.State.evPrecommit TM.forkS3 r q v)
              (And (= Nat r 0) (And (= TM.Val v TM.Val.v1) (TM.State.msgsPrecommit TM.forkS5 0 q TM.Val.v1)))))))

    (a/theorem TM.n4f2_fork_reachable []
      (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS6)
      (have hr0 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS0))
      (apply Writ.RTS.reachable.init) (exact True.intro)
      (refine' (And.intro _ (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h) (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h))))
      (intro q hq)
      (refine' (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Step.propose) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none) (And.intro _ _)))))))
      (intro r v h) (rcases h with [_ [hf _]]) (rcases hq with (or h1 h2)) (subst h1) (rcases hf with (or c1 c2)) (cases c1) (cases c2) (subst h2) (rcases hf with (or c1 c2)) (cases c1) (cases c2)
      (intro r v h) (rcases h with [_ [hf _]]) (rcases hq with (or h1 h2)) (subst h1) (rcases hf with (or c1 c2)) (cases c1) (cases c2) (subst h2) (rcases hf with (or c1 c2)) (cases c1) (cases c2)
      ;; Step 0 -> 1: p1 prevotes v0
      (have hr1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS1))
      (refine' (Writ.RTS.reachable.step TM.forkS0 TM.forkS1 hr0 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.uponProposalInPropose TM.forkS0 TM.forkS1 TM.Proc.p1 TM.Val.v0 TM.Val.v0
                 TM.corr_n4f2_p1 (Eq.refl TM.Step.propose) True.intro
                 (Or.inl (And.intro (Eq.refl TM.Val.v0) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Or.inl (Eq.refl TM.ROpt.none)))))
                 (Eq.refl _) (Eq.refl TM.Step.prevote) _ (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      ;; Step 1 -> 2: p1 locks and precommits v0 (quorum {p1, p3, p4})
      (have hr2 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS2))
      (refine' (Writ.RTS.reachable.step TM.forkS1 TM.forkS2 hr1 _))
      (refine' (Exists.intro Unit.unit _))
      (have hp1 (TM.Polka (TM.State.msgsPrevote TM.forkS1) 0 TM.Val.v0))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0))))
                                                (And.intro (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inl (Eq.refl TM.Val.v0)))))
                                                           (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inl (Eq.refl TM.Val.v0)))))))))))
      (refine' (TM.StepRel.uponProposalInPrevoteLock TM.forkS1 TM.forkS2 TM.Proc.p1 TM.Val.v0 TM.ROpt.none
                 TM.corr_n4f2_p1 (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Step.prevote) True.intro hp1
                 (Eq.refl _) (Eq.refl TM.Step.precommit) _ (Eq.refl _) (Eq.refl TM.Val.v0) _ (Eq.refl (TM.ROpt.some 0)) _ (Eq.refl _)
                 _ _ _ _ _ (Eq.refl _)))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      (intro q h) (exact (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Val.v0) h)))
      (intro r q w h) (exact (False.elim h))
      (intro r q w h) (exact (Or.inr h))
      ;; Step 2 -> 3: p1 decides v0 (precommit quorum {p1, p3, p4})
      (have hr3 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS3))
      (refine' (Writ.RTS.reachable.step TM.forkS2 TM.forkS3 hr2 _))
      (refine' (Exists.intro Unit.unit _))
      (have hq1 (TM.Polka (TM.State.msgsPrecommit TM.forkS2) 0 TM.Val.v0))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0))))
                                                (And.intro (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inl (Eq.refl TM.Val.v0)))))
                                                           (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inl (Eq.refl TM.Val.v0)))))))))))
      (refine' (TM.StepRel.uponProposalInPrecommitNoDecision TM.forkS2 TM.forkS3 TM.Proc.p1 TM.Val.v0 0 TM.ROpt.none
                 TM.corr_n4f2_p1 (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Val.nilVal) True.intro hq1
                 (Eq.refl _) (Eq.refl TM.Step.decided) _ (Eq.refl TM.Val.v0) _ (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ _))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q h) (exact (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Val.v0) h)))
      (intro r q w h) (exact (False.elim h))
      (intro r q w h) (exact (Or.inr h))
      ;; Step 3 -> 4: p2 prevotes v1
      (have hr4 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS4))
      (refine' (Writ.RTS.reachable.step TM.forkS3 TM.forkS4 hr3 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.uponProposalInPropose TM.forkS3 TM.forkS4 TM.Proc.p2 TM.Val.v1 TM.Val.v1
                 TM.corr_n4f2_p2 (Eq.refl TM.Step.propose) True.intro
                 (Or.inl (And.intro (Eq.refl TM.Val.v1) (And.intro (Or.inr (Eq.refl TM.Val.v1)) (Or.inl (Eq.refl TM.ROpt.none)))))
                 (Eq.refl _) (Eq.refl TM.Step.prevote) _ (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      ;; Step 4 -> 5: p2 locks and precommits v1 (quorum {p2, p3, p4})
      (have hr5 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2Tla) Unit.unit TM.forkS5))
      (refine' (Writ.RTS.reachable.step TM.forkS4 TM.forkS5 hr4 _))
      (refine' (Exists.intro Unit.unit _))
      (have hp2 (TM.Polka (TM.State.msgsPrevote TM.forkS4) 0 TM.Val.v1))
      (exact (Or.inr (Or.inr (Or.inr (And.intro (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v1))))
                                                (And.intro (Or.inl (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inr (Eq.refl TM.Val.v1))))))
                                                           (Or.inl (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inr (Eq.refl TM.Val.v1))))))))))))
      (refine' (TM.StepRel.uponProposalInPrevoteLock TM.forkS4 TM.forkS5 TM.Proc.p2 TM.Val.v1 TM.ROpt.none
                 TM.corr_n4f2_p2 (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.Step.prevote) True.intro hp2
                 (Eq.refl _) (Eq.refl TM.Step.precommit) _ (Eq.refl _) (Eq.refl TM.Val.v1) _ (Eq.refl (TM.ROpt.some 0)) _ (Eq.refl _)
                 _ _ _ _ _ (Eq.refl _)))
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      (intro q h) (exact (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Val.v1) h))))
      (intro r q w h) (exact (Or.inl h))
      (intro r q w h) (exact h)
      ;; Step 5 -> 6: p2 decides v1 (precommit quorum {p2, p3, p4})
      (refine' (Writ.RTS.reachable.step TM.forkS5 TM.forkS6 hr5 _))
      (refine' (Exists.intro Unit.unit _))
      (have hq2 (TM.Polka (TM.State.msgsPrecommit TM.forkS5) 0 TM.Val.v1))
      (exact (Or.inr (Or.inr (Or.inr (And.intro (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v1))))
                                                (And.intro (Or.inl (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Or.inr (Eq.refl TM.Val.v1))))))
                                                           (Or.inl (Or.inl (And.intro (Eq.refl Nat.zero) (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Or.inr (Eq.refl TM.Val.v1))))))))))))
      (refine' (TM.StepRel.uponProposalInPrecommitNoDecision TM.forkS5 TM.forkS6 TM.Proc.p2 TM.Val.v1 0 TM.ROpt.none
                 TM.corr_n4f2_p2 (Or.inr (Eq.refl TM.Val.v1)) (Eq.refl TM.Val.nilVal) True.intro hq2
                 (Eq.refl _) (Eq.refl TM.Step.decided) _ (Eq.refl TM.Val.v1) _ (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ _))
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro q h) (exact (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Val.v1) h))))
      (intro r q w h) (exact (Or.inl h))
      (intro r q w h) (exact h))

    (a/theorem TM.n4f2_not_agreement []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla) (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s))))
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f2Tla)
               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s)) Unit.unit TM.forkS6 TM.n4f2_fork_reachable))
      (intro hag)
      (have hv01 (= TM.Val TM.Val.v0 TM.Val.v1))
      (exact (hag TM.Proc.p1 TM.Proc.p2 (Or.inl (Eq.refl TM.Proc.p1)) (Or.inr (Eq.refl TM.Proc.p2))
                  (fn [h :- (= TM.Val TM.Val.v0 TM.Val.nilVal)] (TM.not_valid_nilVal (Eq.mpr (congrArg TM.Valid (Eq.symm h)) (Or.inl (Eq.refl TM.Val.v0)))))
                  (fn [h :- (= TM.Val TM.Val.v1 TM.Val.nilVal)] (TM.not_valid_nilVal (Eq.mpr (congrArg TM.Valid (Eq.symm h)) (Or.inr (Eq.refl TM.Val.v1)))))))
      (cases hv01))

    ;; 5. False twin: .qnt buggy OnRoundCatchup (tlaEvidence = false) breaks EvSubMsgs!
    ;; Faulty p3, p4 send round-1 prevotes (no precommits); p1 catches up to round 1, and buggy
    ;; OnRoundCatchup copies evPv into evPrecommit, putting (1, p3, v0) into evPrecommit \ msgsPrecommit.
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
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 1) (And (TM.isFaultyN4F2 q) (= TM.Val v TM.Val.v0))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugCatchupS1 [] TM.State
      (TM.State.mk
        (fn [q :- TM.Proc] (match q TM.Proc.p1 1 _ 0))
        (fn [_ :- TM.Proc] TM.Step.propose)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.msgsPrevote TM.bugCatchupS0)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 1) (And (TM.isFaultyN4F2 q) (= TM.Val v TM.Val.v0))))
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 1) (And (TM.isFaultyN4F2 q) (= TM.Val v TM.Val.v0))))))

    (a/theorem TM.qnt_bug_breaks_ev_sub_msgs []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug) (fn [_ :- Unit, s :- TM.State] (TM.EvSubMsgs s))))
      (have hr0 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug) Unit.unit TM.bugCatchupS0))
      (apply Writ.RTS.reachable.init) (exact True.intro)
      (refine' (And.intro _ (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h) (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h))))
      (intro q hq)
      (refine' (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Step.propose) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none) (And.intro _ (fn [r :- Nat, v :- TM.Val, h :- False] h))))))))
      (intro r v h) (rcases h with [_ [hf _]]) (rcases hq with (or h1 h2)) (subst h1) (rcases hf with (or c1 c2)) (cases c1) (cases c2) (subst h2) (rcases hf with (or c1 c2)) (cases c1) (cases c2)
      (have hr1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug) Unit.unit TM.bugCatchupS1))
      (refine' (Writ.RTS.reachable.step TM.bugCatchupS0 TM.bugCatchupS1 hr0 _))
      (refine' (Exists.intro Unit.unit _))
      (have ht1 (TM.HasThreshold1 (fn [q :- TM.Proc]
                  (Or (Exists (fn [w :- TM.Val] (Exists (fn [vr :- TM.ROpt] False))))
                      (Or (Exists (fn [w :- TM.Val] (And (TM.isFaultyN4F2 q) (= TM.Val w TM.Val.v0))))
                          (Exists (fn [w :- TM.Val] False)))))))
      (apply Or.inr) (apply Or.inr) (apply Or.inr) (apply Or.inr) (apply Or.inr)
      (refine' (And.intro _ _))
      (apply Or.inr) (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Eq.refl TM.Val.v0)))
      (apply Or.inr) (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (exact (And.intro (Or.inr (Eq.refl TM.Proc.p4)) (Eq.refl TM.Val.v0)))
      (refine' (TM.StepRel.onRoundCatchup TM.bugCatchupS0 TM.bugCatchupS1 TM.Proc.p1 1
                 (fn [_ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
                 (fn [q :- TM.Proc, w :- TM.Val] (And (TM.isFaultyN4F2 q) (= TM.Val w TM.Val.v0)))
                 (fn [_ :- TM.Proc, _ :- TM.Val] False)
                 TM.corr_n4f2qnt_p1 _ _ _ _
                 ht1 (Eq.refl (Nat.succ Nat.zero)) _ (Eq.refl TM.Step.propose) _
                 (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) _ _))
      (intro hdec) (cases hdec)
      (omega)
      (intro q w h) (exact (And.intro (Eq.refl (Nat.succ Nat.zero)) h))
      (intro q w h) (exact (False.elim h))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q _) (rfl)
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (Or.inr h)) (intro h) (rcases h with (or hf hr)) (exact (False.elim hf)) (exact hr)
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (Or.inr h)) (intro h) (rcases h with (or hf hr)) (exact (False.elim hf)) (exact hr)
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f2QntBug)
               (fn [_ :- Unit, s :- TM.State] (TM.EvSubMsgs s)) Unit.unit TM.bugCatchupS1 hr1))
      (intro hev)
      (exact ((And.right hev) 1 TM.Proc.p3 TM.Val.v0 (And.intro (Eq.refl (Nat.succ Nat.zero)) (And.intro (Or.inl (Eq.refl TM.Proc.p3)) (Eq.refl TM.Val.v0))))))

    ;; 6. False twin: .qnt buggy OnQuorumOfNilPrevotes (tlaEvidence = false) breaks LockInv!
    ;; p1 locks v0 in round 0 (putting round-0 v0 polka into evPrevote), advances to round 1,
    ;; times out, and takes buggy OnQuorumOfNilPrevotes (evPrevote' = pv_nil U evPrecommit),
    ;; wiping out round-0 evPrevote while lockedRound p1 = some 0, lockedVal p1 = v0!
    (a/defn TM.bugNilS0 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [_ :- TM.Proc] TM.Step.propose)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= TM.Proc q TM.Proc.p4) (Or (And (= Nat r 0) (= TM.Val v TM.Val.v0)) (And (= Nat r 1) (= TM.Val v TM.Val.nilVal)))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugNilS1 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (Or (TM.State.msgsPrevote TM.bugNilS0 r q v) (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p1) (= TM.Val v TM.Val.v0)))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugNilS2 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.prevote TM.Proc.p2 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (Or (TM.State.msgsPrevote TM.bugNilS1 r q v) (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p2) (= TM.Val v TM.Val.v0)))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugNilS3 [] TM.State
      (TM.State.mk
        (fn [_ :- TM.Proc] 0)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.precommit TM.Proc.p2 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Val.v0 _ TM.Val.nilVal))
        (fn [q :- TM.Proc] (match q TM.Proc.p1 (TM.ROpt.some 0) _ TM.ROpt.none))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.bugNilS2)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (= TM.Proc q TM.Proc.p1) (= TM.Val v TM.Val.v0))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 0) (And (= TM.Val v TM.Val.v0) (TM.State.msgsPrevote TM.bugNilS2 0 q TM.Val.v0))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    ;; Catch up p1, p2, p3 to round 1 (using proposals in msgsPropose, which holds True for all!)
    (a/defn TM.bugNilS4 [] TM.State
      (TM.State.mk
        (fn [q :- TM.Proc] (match q TM.Proc.p1 1 _ 0))
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.propose TM.Proc.p2 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (TM.State.lockedVal TM.bugNilS3)
        (TM.State.lockedRound TM.bugNilS3)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.bugNilS2)
        (TM.State.msgsPrecommit TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugNilS5 [] TM.State
      (TM.State.mk
        (fn [q :- TM.Proc] (match q TM.Proc.p1 1 TM.Proc.p3 1 _ 0))
        (TM.State.step TM.bugNilS4)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (TM.State.lockedVal TM.bugNilS3)
        (TM.State.lockedRound TM.bugNilS3)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.bugNilS2)
        (TM.State.msgsPrecommit TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    ;; p1 and p3 time out in round 1 (proposer 1 = p2, so p1 != p2 and p3 != p2!) -> nil prevote quorum {p1, p3, p4}!
    (a/defn TM.bugNilS6 [] TM.State
      (TM.State.mk
        (TM.State.round TM.bugNilS5)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.prevote TM.Proc.p2 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (TM.State.lockedVal TM.bugNilS3)
        (TM.State.lockedRound TM.bugNilS3)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (Or (TM.State.msgsPrevote TM.bugNilS2 r q v) (And (= Nat r 1) (And (= TM.Proc q TM.Proc.p1) (= TM.Val v TM.Val.nilVal)))))
        (TM.State.msgsPrecommit TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/defn TM.bugNilS7 [] TM.State
      (TM.State.mk
        (TM.State.round TM.bugNilS5)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.prevote TM.Proc.p2 TM.Step.prevote TM.Proc.p3 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (TM.State.lockedVal TM.bugNilS3)
        (TM.State.lockedRound TM.bugNilS3)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (Or (TM.State.msgsPrevote TM.bugNilS6 r q v) (And (= Nat r 1) (And (= TM.Proc q TM.Proc.p3) (= TM.Val v TM.Val.nilVal)))))
        (TM.State.msgsPrecommit TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (TM.State.evPrevote TM.bugNilS3)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    ;; Step 7 -> 8: p1 takes buggy .qnt OnQuorumOfNilPrevotes (evPrevote' = pv_nil(round 1) U evPrecommit(empty))!
    (a/defn TM.bugNilS8 [] TM.State
      (TM.State.mk
        (TM.State.round TM.bugNilS5)
        (fn [q :- TM.Proc] (match q TM.Proc.p1 TM.Step.precommit TM.Proc.p2 TM.Step.prevote TM.Proc.p3 TM.Step.prevote _ TM.Step.propose))
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (TM.State.lockedVal TM.bugNilS3)
        (TM.State.lockedRound TM.bugNilS3)
        (fn [_ :- TM.Proc] TM.Val.nilVal)
        (fn [_ :- TM.Proc] TM.ROpt.none)
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
        (TM.State.msgsPrevote TM.bugNilS7)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (Or (TM.State.msgsPrecommit TM.bugNilS3 r q v) (And (= Nat r 1) (And (= TM.Proc q TM.Proc.p1) (= TM.Val v TM.Val.nilVal)))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] False)
        (fn [r :- Nat, q :- TM.Proc, v :- TM.Val] (And (= Nat r 1) (And (= TM.Val v TM.Val.nilVal) (TM.State.msgsPrevote TM.bugNilS7 1 q TM.Val.nilVal))))
        (fn [_ :- Nat, _ :- TM.Proc, _ :- TM.Val] False)))

    (a/theorem TM.qnt_bug_breaks_ev_polka []
      (Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug) (fn [_ :- Unit, s :- TM.State] (TM.LockInv TM.n4f1QntBug s))))
      (have hr0 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS0))
      (apply Writ.RTS.reachable.init) (exact True.intro)
      (refine' (And.intro _ (And.intro (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h) (fn [r :- Nat, q :- TM.Proc, v :- TM.Val, h :- False] h))))
      (intro q hq)
      (refine' (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Step.propose) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.Val.nilVal) (And.intro (Eq.refl TM.ROpt.none) (And.intro _ (fn [r :- Nat, v :- TM.Val, h :- False] h))))))))
      (intro r v h) (rcases h with [hq4 _]) (rcases hq with (or h1 (or h2 h3))) (subst h1) (cases hq4) (subst h2) (cases hq4) (subst h3) (cases hq4)
      ;; 0 -> 1: p1 prevotes v0
      (have hr1 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS1))
      (refine' (Writ.RTS.reachable.step TM.bugNilS0 TM.bugNilS1 hr0 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.uponProposalInPropose TM.bugNilS0 TM.bugNilS1 TM.Proc.p1 TM.Val.v0 TM.Val.v0
                 TM.corr_n4f1qnt_p1 (Eq.refl TM.Step.propose) True.intro
                 (Or.inl (And.intro (Eq.refl TM.Val.v0) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Or.inl (Eq.refl TM.ROpt.none)))))
                 (Eq.refl _) (Eq.refl TM.Step.prevote) _ (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      ;; 1 -> 2: p2 prevotes v0
      (have hr2 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS2))
      (refine' (Writ.RTS.reachable.step TM.bugNilS1 TM.bugNilS2 hr1 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.uponProposalInPropose TM.bugNilS1 TM.bugNilS2 TM.Proc.p2 TM.Val.v0 TM.Val.v0
                 TM.corr_n4f1qnt_p2 (Eq.refl TM.Step.propose) True.intro
                 (Or.inl (And.intro (Eq.refl TM.Val.v0) (And.intro (Or.inl (Eq.refl TM.Val.v0)) (Or.inl (Eq.refl TM.ROpt.none)))))
                 (Eq.refl _) (Eq.refl TM.Step.prevote) _ (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      (intro q hnq) (cases q) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p2)))) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      ;; 2 -> 3: p1 locks v0 in round 0 (polka {p1, p2, p4})
      (have hr3 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS3))
      (refine' (Writ.RTS.reachable.step TM.bugNilS2 TM.bugNilS3 hr2 _))
      (refine' (Exists.intro Unit.unit _))
      (have hpk0 (TM.Polka (TM.State.msgsPrevote TM.bugNilS2) 0 TM.Val.v0))
      (exact (Or.inr (Or.inl (And.intro (Or.inl (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.v0)))))
                                        (And.intro (Or.inr (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Proc.p2) (Eq.refl TM.Val.v0))))
                                                   (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Or.inl (And.intro (Eq.refl Nat.zero) (Eq.refl TM.Val.v0)))))))))))
      (refine' (TM.StepRel.uponProposalInPrevoteLock TM.bugNilS2 TM.bugNilS3 TM.Proc.p1 TM.Val.v0 TM.ROpt.none
                 TM.corr_n4f1qnt_p1 (Or.inl (Eq.refl TM.Val.v0)) (Eq.refl TM.Step.prevote) True.intro hpk0
                 (Eq.refl _) (Eq.refl TM.Step.precommit) _ (Eq.refl _) (Eq.refl TM.Val.v0) _ (Eq.refl (TM.ROpt.some 0)) _ (Eq.refl _)
                 _ _ _ _ _ (Eq.refl _)))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w h) (exact (Or.inr h))
      (intro r q w h) (exact (False.elim h))
      (intro q h) (exact (And.intro (Eq.refl Nat.zero) (And.intro (Eq.refl TM.Val.v0) h)))
      (intro r q w h) (exact (False.elim h))
      (intro r q w h) (exact (Or.inr h))
      ;; 3 -> 4: p1 catches up to round 1 (empty evPv/evPc, nonempty evPr)
      (have ht1Prop (TM.HasThreshold1 (fn [q :- TM.Proc]
                      (Or (Exists (fn [w :- TM.Val] (Exists (fn [vr :- TM.ROpt] True))))
                          (Or (Exists (fn [w :- TM.Val] False)) (Exists (fn [w :- TM.Val] False)))))))
      (apply Or.inl) (refine' (And.intro _ _))
      (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (refine' (Exists.intro TM.ROpt.none _)) (exact True.intro)
      (apply Or.inl) (refine' (Exists.intro TM.Val.v0 _)) (refine' (Exists.intro TM.ROpt.none _)) (exact True.intro)
      (have hr4 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS4))
      (refine' (Writ.RTS.reachable.step TM.bugNilS3 TM.bugNilS4 hr3 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.onRoundCatchup TM.bugNilS3 TM.bugNilS4 TM.Proc.p1 1
                 (fn [_ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
                 (fn [_ :- TM.Proc, _ :- TM.Val] False) (fn [_ :- TM.Proc, _ :- TM.Val] False)
                 TM.corr_n4f1qnt_p1 _ _ _ _
                 ht1Prop (Eq.refl (Nat.succ Nat.zero)) _ (Eq.refl TM.Step.propose) _
                 (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) _ _))
      (intro hdec) (cases hdec)
      (omega)
      (intro q w h) (exact (False.elim h))
      (intro q w h) (exact (False.elim h))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (Or.inl h)) (intro h) (rcases h with (or ho [_ hf])) (exact ho) (exact (False.elim hf))
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (False.elim h)) (intro h) (rcases h with (or hf [_ hf2])) (exact hf) (exact hf2)
      ;; 4 -> 5: p3 catches up to round 1
      (have hr5 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS5))
      (refine' (Writ.RTS.reachable.step TM.bugNilS4 TM.bugNilS5 hr4 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.onRoundCatchup TM.bugNilS4 TM.bugNilS5 TM.Proc.p3 1
                 (fn [_ :- TM.Proc, _ :- TM.Val, _ :- TM.ROpt] True)
                 (fn [_ :- TM.Proc, _ :- TM.Val] False) (fn [_ :- TM.Proc, _ :- TM.Val] False)
                 TM.corr_n4f1qnt_p3 _ _ _ _
                 ht1Prop (Eq.refl (Nat.succ Nat.zero)) _ (Eq.refl TM.Step.propose) _
                 (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _) _ _))
      (intro hdec) (cases hdec)
      (omega)
      (intro q w h) (exact (False.elim h))
      (intro q w h) (exact (False.elim h))
      (intro q hnq) (cases q) (rfl) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p3)))) (rfl)
      (intro q _) (rfl)
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (Or.inl h)) (intro h) (rcases h with (or ho [_ hf])) (exact ho) (exact (False.elim hf))
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (False.elim h)) (intro h) (rcases h with (or hf [_ hf2])) (exact hf) (exact hf2)
      ;; 5 -> 6: p1 times out in round 1 (proposer 1 = p2 != p1)
      (have hr6 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS6))
      (refine' (Writ.RTS.reachable.step TM.bugNilS5 TM.bugNilS6 hr5 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.onTimeoutPropose TM.bugNilS5 TM.bugNilS6 TM.Proc.p1
                 TM.corr_n4f1qnt_p1 (Eq.refl TM.Step.propose) _
                 (Eq.refl _) (Eq.refl TM.Step.prevote) _ (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      (intro h) (cases h)
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      ;; 6 -> 7: p3 times out in round 1 (proposer 1 = p2 != p3)
      (have hr7 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS7))
      (refine' (Writ.RTS.reachable.step TM.bugNilS6 TM.bugNilS7 hr6 _))
      (refine' (Exists.intro Unit.unit _))
      (refine' (TM.StepRel.onTimeoutPropose TM.bugNilS6 TM.bugNilS7 TM.Proc.p3
                 TM.corr_n4f1qnt_p3 (Eq.refl TM.Step.propose) _
                 (Eq.refl _) (Eq.refl TM.Step.prevote) _ (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ (Eq.refl _) (Eq.refl _) (Eq.refl _)))
      (intro h) (cases h)
      (intro q hnq) (cases q) (rfl) (rfl) (exact (False.elim (hnq (Eq.refl TM.Proc.p3)))) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      ;; 7 -> 8: p1 takes buggy .qnt OnQuorumOfNilPrevotes (nil polka {p1, p3, p4} in round 1)
      (have hr8 (Writ.RTS.reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug) Unit.unit TM.bugNilS8))
      (refine' (Writ.RTS.reachable.step TM.bugNilS7 TM.bugNilS8 hr7 _))
      (refine' (Exists.intro Unit.unit _))
      (have hpkNil (TM.Polka (TM.State.msgsPrevote TM.bugNilS7) 1 TM.Val.nilVal))
      (exact (Or.inr (Or.inr (Or.inl (And.intro (Or.inl (Or.inr (And.intro (Eq.refl (Nat.succ Nat.zero)) (And.intro (Eq.refl TM.Proc.p1) (Eq.refl TM.Val.nilVal)))))
                                                (And.intro (Or.inr (And.intro (Eq.refl (Nat.succ Nat.zero)) (And.intro (Eq.refl TM.Proc.p3) (Eq.refl TM.Val.nilVal))))
                                                           (Or.inl (Or.inl (Or.inl (Or.inl (And.intro (Eq.refl TM.Proc.p4) (Or.inr (And.intro (Eq.refl (Nat.succ Nat.zero)) (Eq.refl TM.Val.nilVal))))))))))))))
      (refine' (TM.StepRel.onQuorumOfNilPrevotes TM.bugNilS7 TM.bugNilS8 TM.Proc.p1
                 TM.corr_n4f1qnt_p1 (Eq.refl TM.Step.prevote) hpkNil
                 (Eq.refl _) (Eq.refl TM.Step.precommit) _ (Eq.refl _) (Eq.refl _) (Eq.refl _) (Eq.refl _)
                 _ _ _ (Eq.refl _)))
      (intro q hnq) (cases q) (exact (False.elim (hnq (Eq.refl TM.Proc.p1)))) (rfl) (rfl) (rfl)
      (intro r q w h) (exact h)
      (intro r q w h) (exact (Or.inl h))
      (intro r q w) (refine' (Iff.intro _ _)) (intro h) (exact (Or.inl h)) (intro h) (rcases h with (or ho hf)) (exact ho) (exact (False.elim hf))
      ;; In s8, lockedRound p1 = some 0, lockedVal p1 = v0, yet evPrevote has NO round-0 entries!
      (apply (Writ.RTS.not_invariant_of_reachable Unit TM.State Unit (TM.rts TM.n4f1QntBug)
               (fn [_ :- Unit, s :- TM.State] (TM.LockInv TM.n4f1QntBug s)) Unit.unit TM.bugNilS8 hr8))
      (intro hlock)
      (have hpk (TM.Polka (TM.State.evPrevote TM.bugNilS8) 0 TM.Val.v0))
      (exact (And.right (And.right (And.right ((And.left (And.right (hlock TM.Proc.p1 (Or.inl (Eq.refl TM.Proc.p1))))) 0 (Eq.refl (TM.ROpt.some 0)))))))
      (unfold TM.Polka TM.HasQuorum at hpk)
      (rcases hpk with (or [h1 _] (or [h1 _] (or [h1 _] [h2 _]))))
      (have h01 (= Nat 0 1)) (exact (And.left h1)) (cases h01)
      (have h01 (= Nat 0 1)) (exact (And.left h1)) (cases h01)
      (have h01 (= Nat 0 1)) (exact (And.left h1)) (cases h01)
      (have h01 (= Nat 0 1)) (exact (And.left h2)) (cases h01))])

(defn- declared? [n] (some? (env/lookup (a/env) (name/from-string (str n)))))

(def all-theorems
  "The seven top-level kernel-checked Tendermint induction and refutation theorems."
  ["TM.typedInv_inductive"
   "TM.n4f1_agreement"
   "TM.n4f1_validity"
   "TM.n4f2_accountability"
   "TM.n4f2_not_agreement"
   "TM.qnt_bug_breaks_ev_sub_msgs"
   "TM.qnt_bug_breaks_ev_polka"])

(defn check-all!
  "Admit and kernel-check the full Tendermint unbounded induction suite (positive theorems
  for n4_f1 Agreement, n4_f1 Validity, n4_f2 Accountability with full evidence state and
  arbitrary subset draws; negative refutations for n4_f2 Agreement and the .qnt's buggy
  OnRoundCatchup / OnQuorumOfNilPrevotes)."
  []
  (rch/install-library!)
  (when-not (declared? "TM.qnt_bug_breaks_ev_polka")
    (rch/eval-forms! (vec (concat base-forms inv-forms lemma-forms safety-forms induction-forms negative-forms))))
  :ok)
