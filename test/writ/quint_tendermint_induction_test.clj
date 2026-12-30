(ns writ.quint-tendermint-induction-test
  "writ.spec-demo.quint-tendermint-kernel-proof's theorems (issues #221 and #223, writ-c7d.151
  and writ-c7d.168): Agreement and Validity at n4_f1 and Accountability at n4_f2 for the Lean
  model `TM.StepRel` with rounds unbounded, under the TLA+ evidence updates and the .qnt's, by
  the inductive invariant and lock lemma of TendermintAccInv_004_draft.tla.

  Each theorem's statement is compared with the one written here, and rests on Lean's standard
  axioms (propext, Quot.sound, Classical.choice); a sorry proof is seen to rest on sorryAx, and
  misapplied lemmas are refused.

  The Lean model is written by hand.  What ties it to the Clojure model
  writ.spec-demo.quint-tendermint here is that the three runs refuted in Lean, replayed step
  by step in Clojure, end where the Lean proof says: a check of those runs, not a proof that
  the two models agree."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.kernel.tc :as ktc]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]
            [writ.spec-demo.quint-tendermint :as t]
            [writ.spec-demo.quint-tendermint-kernel-proof :as kp]))

(use-fixtures :once core-support/isolated-session)

(def ^:private n4-f1-tla (assoc t/n4-f1 :tla-evidence true))
(def ^:private n4-f2-tla (assoc t/n4-f2 :tla-evidence true))

(defn- assert-kernel-theorem!
  "Assert theorem `thm` is declared in the kernel env, has a statement definitionally equal
  to `expected-form`, and depends only on Lean's standard axioms."
  [thm expected-form]
  (let [stmt (rch/statement thm)
        ax (a/collect-axioms thm)]
    (is (some? stmt) (str thm " missing from kernel env"))
    (when stmt
      (is (ktc/def-eq? (ktc/mk-tc (a/env)) stmt (core-support/term expected-form))
          (str thm " statement mismatch")))
    (is (some? ax) (str thm " axioms must be non-nil"))
    (is (every? rch/allowed-axioms ax) (str thm " unexpected axioms: " (pr-str ax)))
    ax))

(defn- rts-invariant-form [inst-sym pred-sym]
  (list 'Writ.RTS.Invariant 'Unit 'TM.State 'Unit (list 'TM.rts inst-sym)
        (list 'fn ['_ :- 'Unit, 's :- 'TM.State] (list pred-sym inst-sym 's))))

(deftest unbounded-n4-f1-agreement-and-validity-are-kernel-checked
  (is (= :ok (kp/check-all!)))
  (testing "TypedInv is an inductive invariant over all 10 Tendermint actions for any TLA+ instance"
    (assert-kernel-theorem!
     "TM.typedInv_inductive"
     '(forall [inst :- TM.Inst, htla :- (= Bool (TM.Inst.tlaEvidence inst) Bool.true)]
              (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst)
                                  (fn [_ :- Unit, s :- TM.State] (TM.TypedInv inst s))))))
  (testing "n4_f1 Agreement holds for every reachable state over unbounded rounds (r : Nat)"
    (assert-kernel-theorem!
     "TM.n4f1_agreement"
     (rts-invariant-form 'TM.n4f1 'TM.Agreement)))
  (testing "n4_f1 Validity holds for every reachable state over unbounded rounds (r : Nat)"
    (assert-kernel-theorem!
     "TM.n4f1_validity"
     (rts-invariant-form 'TM.n4f1 'TM.Validity)))
  (testing "n4_f1 Agreement and Validity also hold for the .qnt (tlaEvidence = false) via 0-axiom core simulation"
    (let [sim-ax (a/collect-axioms "TM.reachable_sim_core")]
      (is (some? sim-ax))
      (is (empty? sim-ax)))
    (assert-kernel-theorem!
     "TM.n4f1_qnt_agreement"
     (rts-invariant-form 'TM.n4f1QntBug 'TM.Agreement))
    (assert-kernel-theorem!
     "TM.n4f1_qnt_validity"
     (rts-invariant-form 'TM.n4f1QntBug 'TM.Validity))))

(deftest unbounded-n4-f2-accountability-is-kernel-checked
  (is (= :ok (kp/check-all!)))
  (testing "at n4_f2 (both .qnt and TLA+), no reachable state ever has a nil-prevote quorum (0 axioms)"
    (let [ax (assert-kernel-theorem!
              "TM.n4f2_no_nil_quorum"
              '(forall [inst :- TM.Inst, hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr)]
                       (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst)
                                           (fn [_ :- Unit, s :- TM.State] (TM.NoNilQuorum s)))))]
      (is (empty? ax))))
  (testing "n4_f2 Accountability holds for TLA+ over unbounded rounds with full evidence state and arbitrary subset draws"
    (assert-kernel-theorem!
     "TM.n4f2_accountability"
     '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla)
                          (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s)))))
  (testing "relaxed QntInv is inductive for .qnt n4_f2 (tlaEvidence = false) without evPrecommit <= msgsPrecommit"
    (assert-kernel-theorem!
     "TM.n4f2_qnt_qntInv_inductive"
     '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                          (fn [_ :- Unit, s :- TM.State] (TM.QntInv TM.n4f2QntBug s)))))
  (testing "n4_f2 Accountability holds even for the .qnt (tlaEvidence = false) over unbounded rounds (writ#221)"
    (assert-kernel-theorem!
     "TM.n4f2_qnt_accountability"
     '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                          (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s)))))
  (testing "every theorem in kp/all-theorems is declared and depends only on Lean's standard axioms"
    (doseq [thm kp/all-theorems
            :let [ax (a/collect-axioms thm)]]
      (is (some? (rch/statement thm)) (str thm " missing"))
      (is (some? ax) (str thm " axioms nil"))
      (is (every? rch/allowed-axioms ax) (str thm " unexpected axioms: " (pr-str ax))))))

(deftest false-twins-are-refuted-constructively-in-the-kernel
  (is (= :ok (kp/check-all!)))
  (testing "n4_f2 Agreement is constructively refuted for TLA+ (8-step round-3 fork trace, 0 axioms)"
    (let [ax (assert-kernel-theorem!
              "TM.n4f2_not_agreement"
              (list 'Not (rts-invariant-form 'TM.n4f2Tla 'TM.Agreement)))]
      (is (empty? ax))))
  (testing "n4_f2 Agreement is constructively refuted for .qnt too (0 axioms)"
    (let [ax (assert-kernel-theorem!
              "TM.n4f2_qnt_not_agreement"
              (list 'Not (rts-invariant-form 'TM.n4f2QntBug 'TM.Agreement)))]
      (is (empty? ax))))
  (testing ".qnt buggy OnRoundCatchup is constructively refuted for EvSubMsgs at n4_f2 (1-step trace, 0 axioms), while Accountability still holds"
    (let [ax (assert-kernel-theorem!
              "TM.qnt_bug_breaks_ev_sub_msgs"
              '(Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                                        (fn [_ :- Unit, s :- TM.State] (TM.EvSubMsgs s)))))]
      (is (empty? ax))))
  (testing ".qnt buggy OnQuorumOfNilPrevotes is constructively refuted for LockInv at n4_f1 (28-step trace, 0 axioms)"
    (let [ax (assert-kernel-theorem!
              "TM.qnt_bug_breaks_ev_polka"
              (list 'Not (rts-invariant-form 'TM.n4f1QntBug 'TM.LockInv)))]
      (is (empty? ax)))))

(deftest sorry-and-broken-proofs-are-refused
  (is (= :ok (kp/check-all!)))
  (testing "a sorry proof of n4_f2 Agreement introduces sorryAx and fails the standard-axioms check"
    (binding [*out* (java.io.StringWriter.) *err* (java.io.StringWriter.)]
      (rch/eval-forms!
       '[(a/theorem TM.cheat_n4f2_agreement []
           (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla)
                               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s)))
           (sorry))]))
    (let [ax (a/collect-axioms "TM.cheat_n4f2_agreement")]
      (is (some #{"sorryAx"} ax))
      (is (not (every? rch/allowed-axioms ax)))))
  (testing "applying TM.typedInv_inductive to .qnt buggy n4f2QntBug (tlaEvidence = false) is refused"
    (let [ex (try
               (binding [*out* (java.io.StringWriter.)]
                 (rch/eval-forms!
                  '[(a/theorem TM.bad_qnt_inductive []
                      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                                          (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f2QntBug s)))
                      (exact (TM.typedInv_inductive TM.n4f2QntBug (Eq.refl Bool.true))))]))
               nil
               (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :tactic-error (:kind (ex-data ex))))
      (is (nil? (rch/statement "TM.bad_qnt_inductive")))))
  (testing "applying the n4_f1 Agreement lemma to n4_f2 is refused"
    (let [ex (try
               (binding [*out* (java.io.StringWriter.)]
                 (rch/eval-forms!
                  '[(a/theorem TM.bad_n4f2_agreement []
                      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla)
                                          (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s)))
                      (exact (Writ.RTS.Invariant.mono Unit TM.State Unit (TM.rts TM.n4f2Tla)
                               (fn [_ :- Unit, s :- TM.State] (TM.TypedInv TM.n4f2Tla s))
                               (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f2Tla s))
                               (TM.typedInv_inductive TM.n4f2Tla (Eq.refl Bool.true))
                               (fn [_ :- Unit, s :- TM.State, h :- (TM.TypedInv TM.n4f2Tla s)]
                                 (TM.typedInv_implies_n4f1_agreement s h)))))]))
               nil
               (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :tactic-error (:kind (ex-data ex))))
      (is (nil? (rch/statement "TM.bad_n4f2_agreement")))))
  (testing "applying TM.qntInv_inductive to .qnt n4_f1 (where nil quorums can form) is refused"
    (let [ex (try
               (binding [*out* (java.io.StringWriter.)]
                 (rch/eval-forms!
                  '[(a/theorem TM.bad_n4f1_qnt_inv []
                      (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug)
                                          (fn [_ :- Unit, s :- TM.State] (TM.QntInv TM.n4f1QntBug s)))
                      (exact (TM.qntInv_inductive TM.n4f1QntBug (Or.inr (Eq.refl TM.n4f2Corr)))))]))
               nil
               (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :tactic-error (:kind (ex-data ex))))
      (is (nil? (rch/statement "TM.bad_n4f1_qnt_inv"))))))

;; --- Lockstep cross-check against writ.spec-demo.quint-tendermint --------------------------

(defn- ev-sub-msgs?
  "Clojure mirror of TM.EvSubMsgs: every evidence prevote/precommit belongs to msgs."
  [s]
  (let [all-pv (apply set/union (vals (:msgs-prevote s)))
        all-pc (apply set/union (vals (:msgs-precommit s)))]
    (and (set/subset? (:evidence-prevote s) all-pv)
         (set/subset? (:evidence-precommit s) all-pc))))

(defn- ev-polka?
  "Does :evidence-prevote contain a quorum (threshold2) of prevotes for v in round r?"
  [m s r v]
  (>= (count (set (for [msg (:evidence-prevote s)
                        :when (and (= r (:round msg)) (= v (:id msg)))]
                    (:src msg))))
      (t/threshold2 m)))

(defn- clj-no-future?
  "Clojure mirror of TM.NoFuture: no correct process has prevotes/precommits in future rounds
  or ahead of its current step."
  [m s]
  (every? (fn [p]
            (let [rp (get-in s [:round p])
                  stp (get-in s [:step p])
                  has-pv? (fn [r] (some #(= p (:src %)) (get-in s [:msgs-prevote r])))
                  has-pc? (fn [r] (some #(= p (:src %)) (get-in s [:msgs-precommit r])))]
              (and (every? (fn [r] (and (not (has-pv? r)) (not (has-pc? r))))
                           (filter #(> % rp) (t/rounds m)))
                   (or (not= stp "propose") (and (not (has-pv? rp)) (not (has-pc? rp))))
                   (or (not= stp "prevote") (not (has-pc? rp))))))
          (:corr m)))

(defn- clj-no-corr-equiv?
  "Clojure mirror of TM.NoCorrEquiv: no correct process sends two distinct prevotes or
  precommits in the same round."
  [m s]
  (every? (fn [p]
            (every? (fn [r]
                      (let [pvs (set (for [msg (get-in s [:msgs-prevote r]) :when (= p (:src msg))] (:id msg)))
                            pcs (set (for [msg (get-in s [:msgs-precommit r]) :when (= p (:src msg))] (:id msg)))]
                        (and (<= (count pvs) 1) (<= (count pcs) 1))))
                    (t/rounds m)))
          (:corr m)))

(defn- clj-lock-inv?
  "Clojure mirror of TM.LockInv: nil-round implies nil-value, active lock carries an evidence
  polka, and every historical valid precommit by a correct process is dominated by its lock
  and backed by an evidence polka."
  [m s]
  (every? (fn [p]
            (let [rp (get-in s [:round p])
                  stp (get-in s [:step p])
                  lr (get-in s [:locked-round p])
                  lv (get-in s [:locked-value p])]
              (and (if (= lr t/nil-round)
                     (= lv t/nil-value)
                     (and (<= lr rp)
                          (or (not (contains? #{"propose" "prevote"} stp)) (< lr rp))
                          (t/valid? m lv)
                          (ev-polka? m s lr lv)))
                   (every? (fn [r1]
                             (every? (fn [msg]
                                       (let [v1 (:id msg)]
                                         (if (and (= p (:src msg)) (t/valid? m v1))
                                           (and (not= lr t/nil-round)
                                                (<= r1 lr)
                                                (or (not= lr r1) (= lv v1))
                                                (ev-polka? m s r1 v1))
                                           true)))
                                     (get-in s [:msgs-precommit r1])))
                           (t/rounds m)))))
          (:corr m)))

(defn- clj-lock-history?
  "Clojure mirror of TM.LockHistory: if a correct process precommits valid v1 at r1 and later
  prevotes valid v2 != v1 at r2 > r1, an evidence polka for v2 exists in some r in [r1, r2)."
  [m s]
  (every? (fn [p]
            (every? true?
                    (for [r1 (t/rounds m)
                          r2 (t/rounds m) :when (< r1 r2)
                          pc (get-in s [:msgs-precommit r1]) :when (and (= p (:src pc)) (t/valid? m (:id pc)))
                          pv (get-in s [:msgs-prevote r2]) :when (and (= p (:src pv)) (t/valid? m (:id pv))
                                                                      (not= (:id pc) (:id pv)))]
                      (boolean (some #(ev-polka? m s % (:id pv))
                                     (filter #(and (<= r1 %) (< % r2)) (t/rounds m)))))))
          (:corr m)))

(defn- clj-decision-inv?
  "Clojure mirror of TM.DecisionInv: every non-nil decision is valid and backed by an
  evidence precommit quorum."
  [m s]
  (let [ev-pc-quorum? (fn [r v]
                        (>= (count (set (for [msg (:evidence-precommit s)
                                              :when (and (= r (:round msg)) (= v (:id msg)))]
                                          (:src msg))))
                            (t/threshold2 m)))]
    (every? (fn [p]
              (let [dp (get-in s [:decision p])]
                (or (= dp t/nil-value)
                    (and (t/valid? m dp)
                         (some #(ev-pc-quorum? % dp) (t/rounds m))))))
            (:corr m))))

(defn- clj-typed-inv?
  "Complete Clojure mirror of TM.TypedInv (NoFuture + NoCorrEquiv + LockInv + LockHistory +
  DecisionInv + EvSubMsgs)."
  [m s]
  (and (clj-no-future? m s)
       (clj-no-corr-equiv? m s)
       (clj-lock-inv? m s)
       (clj-lock-history? m s)
       (clj-decision-inv? m s)
       (ev-sub-msgs? s)))

(defn- clj-no-faulty-nil-prevote?
  "Clojure mirror of TM.NoFaultyNilPrevote: every nilVal prevote comes from a correct process."
  [m s]
  (every? (fn [r]
            (every? (fn [msg]
                      (or (not= t/nil-value (:id msg))
                          (contains? (:corr m) (:src msg))))
                    (get-in s [:msgs-prevote r])))
          (t/rounds m)))

(defn- clj-decision-inv-real?
  "Clojure mirror of TM.DecisionInvReal: every non-nil decision is valid and backed by a
  quorum present in BOTH msgs-precommit and evidence-precommit."
  [m s]
  (let [real-pc-quorum? (fn [r v]
                          (let [msgs (get-in s [:msgs-precommit r])]
                            (>= (count (set (for [msg (:evidence-precommit s)
                                                  :when (and (= r (:round msg))
                                                             (= v (:id msg))
                                                             (contains? msgs msg))]
                                              (:src msg))))
                                (t/threshold2 m))))]
    (every? (fn [p]
              (let [dp (get-in s [:decision p])]
                (or (= dp t/nil-value)
                    (and (t/valid? m dp)
                         (some #(real-pc-quorum? % dp) (t/rounds m))))))
            (:corr m))))

(defn- clj-qnt-inv?
  "Complete Clojure mirror of TM.QntInv (NoFuture + NoCorrEquiv + LockInv + LockHistory +
  DecisionInvReal + EvPrevoteSubMsgs + NoFaultyNilPrevote)."
  [m s]
  (let [all-pv (apply set/union (vals (:msgs-prevote s)))]
    (and (clj-no-future? m s)
         (clj-no-corr-equiv? m s)
         (clj-lock-inv? m s)
         (clj-lock-history? m s)
         (clj-decision-inv-real? m s)
         (set/subset? (:evidence-prevote s) all-pv)
         (clj-no-faulty-nil-prevote? m s))))

(defn- replay-n4f2-fork [m]
  ;; Lockstep replay of TM.n4f2_fork_reachable (8 steps in round 3, faulty proposer p4):
  ;; exact minimal legal initial draw from faulty-proposals / faulty-pres (no nilVal votes).
  (let [pr3 (set (for [q (:faulty m) v (:valid-values m)]
                   {:src q :round 3 :proposal v :valid-round t/nil-round}))
        pv3 (set (for [q (:faulty m) v (:valid-values m)]
                   {:src q :round 3 :id v}))
        s0 (t/init-state m pr3 pv3 pv3)]
    (assert (set/subset? pr3 (t/faulty-proposals m)))
    (assert (set/subset? pv3 (t/faulty-pres m)))
    (-> s0
        (#(t/on-round-catchup m % "p1" 3 pr3 #{} #{}))
        (#(t/on-round-catchup m % "p2" 3 pr3 #{} #{}))
        (#(t/upon-proposal-in-propose m % "p1" "v0"))
        (#(t/upon-proposal-in-prevote-or-commit-and-prevote m % "p1" "v0" t/nil-round))
        (#(t/upon-proposal-in-precommit-no-decision m % "p1" "v0" 3 t/nil-round))
        (#(t/upon-proposal-in-propose m % "p2" "v1"))
        (#(t/upon-proposal-in-prevote-or-commit-and-prevote m % "p2" "v1" t/nil-round))
        (#(t/upon-proposal-in-precommit-no-decision m % "p2" "v1" 3 t/nil-round)))))

(defn- replay-bug-catchup [m]
  (let [pv1 #{{:src "p3" :round 1 :id "v0"} {:src "p4" :round 1 :id "v0"}}
        s0 (t/init-state m #{} pv1 #{})]
    (assert (set/subset? pv1 (t/faulty-pres m)))
    (t/on-round-catchup m s0 "p1" 1 #{} pv1 #{})))

(defn- advance-timeout-round [m s r]
  (let [prop ((:proposer m) r)
        others (sort (disj (:corr m) prop))
        s1 (reduce (fn [st p] (t/on-timeout-propose m st p)) s others)
        pv (into #{{:src "p4" :round r :id "v0"}}
                 (map (fn [q] {:src q :round r :id t/nil-value}) others))
        s2 (reduce (fn [st p] (t/upon-quorum-of-prevotes-any m st p pv)) s1 others)
        pc (into #{{:src "p4" :round r :id "v1"}}
                 (map (fn [q] {:src q :round r :id t/nil-value}) others))]
    (reduce (fn [st p] (t/upon-quorum-of-precommits-any m st p pc)) s2 (sort (:corr m)))))

(defn- replay-bug-nil-prevotes [m]
  ;; Lockstep replay of TM.qnt_bug_breaks_ev_polka (28 steps across rounds 0 -> 1 -> 2 -> 3):
  ;; exact legal initial draw matching TM.bugNilInit (no proposals, no nilVal faulty votes).
  (let [pv-init (set (for [r (t/rounds m)] {:src "p4" :round r :id "v0"}))
        pc-init (set (for [r (t/rounds m)] {:src "p4" :round r :id "v1"}))
        s0 (t/init-state m #{} pv-init pc-init)
        ;; Round 0 (10 steps): p1 locks v0 on polka {p1, p2, p4}; p2, p3 precommit nil;
        ;; all three advance to round 1 on precommits {p2(nil), p3(nil), p4(v1)} (no round-0 v0!)
        s1 (-> s0
               (#(t/insert-proposal m % "p1" "v0"))
               (#(t/upon-proposal-in-propose m % "p1" "v0"))
               (#(t/upon-proposal-in-propose m % "p2" "v0"))
               (#(t/on-timeout-propose m % "p3"))
               (#(t/upon-proposal-in-prevote-or-commit-and-prevote m % "p1" "v0" t/nil-round)))
        pv0 #{{:src "p1" :round 0 :id "v0"}
              {:src "p2" :round 0 :id "v0"}
              {:src "p4" :round 0 :id "v0"}}
        s2 (reduce (fn [st p] (t/upon-quorum-of-prevotes-any m st p pv0)) s1 ["p2" "p3"])
        pc0 #{{:src "p2" :round 0 :id t/nil-value}
              {:src "p3" :round 0 :id t/nil-value}
              {:src "p4" :round 0 :id "v1"}}
        s3 (reduce (fn [st p] (t/upon-quorum-of-precommits-any m st p pc0)) s2 ["p1" "p2" "p3"])
        ;; Rounds 1 and 2 (7 + 7 steps): advance all three to round 3 (proposer p4)
        s4 (-> s3
               (#(advance-timeout-round m % 1))
               (#(advance-timeout-round m % 2)))]
    (assert (set/subset? pv-init (t/faulty-pres m)))
    (assert (set/subset? pc-init (t/faulty-pres m)))
    ;; Round 3 (4 steps): all three time out, p1 fires OnQuorumOfNilPrevotes
    (-> (reduce (fn [st p] (t/on-timeout-propose m st p)) s4 ["p1" "p2" "p3"])
        (#(t/on-quorum-of-nil-prevotes m % "p1")))))

(deftest clojure-model-matches-kernel-counterexamples
  (testing "8-step round-3 n4_f2 fork trace breaks Agreement while preserving TypedInv/QntInv and Accountability for both TLA+ and .qnt"
    (let [s8 (replay-n4f2-fork n4-f2-tla)
          qnt-s8 (replay-n4f2-fork t/n4-f2)]
      (is (some? s8))
      (is (= {"p1" "v0" "p2" "v1"} (:decision s8)))
      (is (not (t/agreement? n4-f2-tla s8)))
      (is (clj-typed-inv? n4-f2-tla s8))
      (is (clj-qnt-inv? n4-f2-tla s8))
      (is (t/accountability? n4-f2-tla s8))
      (is (every? #(t/equivocation-by? s8 %) ["p3" "p4"]))
      (is (some? qnt-s8))
      (is (= {"p1" "v0" "p2" "v1"} (:decision qnt-s8)))
      (is (not (t/agreement? t/n4-f2 qnt-s8)))
      (is (clj-qnt-inv? t/n4-f2 qnt-s8))
      (is (t/accountability? t/n4-f2 qnt-s8))
      (is (every? #(t/equivocation-by? qnt-s8 %) ["p3" "p4"]))))
  (testing "1-step OnRoundCatchup breaks EvSubMsgs/TypedInv in .qnt while preserving QntInv and Accountability, and preserves TypedInv under TLA+"
    (let [qnt-s1 (replay-bug-catchup t/n4-f2)
          tla-s1 (replay-bug-catchup n4-f2-tla)]
      (is (some? qnt-s1))
      (is (not (ev-sub-msgs? qnt-s1)))
      (is (not (clj-typed-inv? t/n4-f2 qnt-s1)))
      (is (clj-qnt-inv? t/n4-f2 qnt-s1))
      (is (t/accountability? t/n4-f2 qnt-s1))
      (is (some? tla-s1))
      (is (ev-sub-msgs? tla-s1))
      (is (clj-typed-inv? n4-f2-tla tla-s1))))
  (testing "28-step OnQuorumOfNilPrevotes wipes locked polka in .qnt but preserves complete TypedInv under TLA+"
    (let [qnt-s28 (replay-bug-nil-prevotes t/n4-f1)
          tla-s28 (replay-bug-nil-prevotes n4-f1-tla)]
      (is (some? qnt-s28))
      (is (= 0 (get-in qnt-s28 [:locked-round "p1"])))
      (is (= "v0" (get-in qnt-s28 [:locked-value "p1"])))
      (is (not (ev-polka? t/n4-f1 qnt-s28 0 "v0")))
      (is (not (clj-typed-inv? t/n4-f1 qnt-s28)))
      (is (some? tla-s28))
      (is (ev-polka? n4-f1-tla tla-s28 0 "v0"))
      (is (clj-typed-inv? n4-f1-tla tla-s28)))))
