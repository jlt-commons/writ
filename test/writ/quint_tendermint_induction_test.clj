(ns writ.quint-tendermint-induction-test
  "Unbounded-round Lean kernel induction for Tendermint n4_f1 Agreement, n4_f1 Validity,
  and n4_f2 Accountability (issue #223, writ-c7d.168), matching Apalache's TypedInv /
  lock-lemma route (TendermintAccInv_004_draft.tla) over the full message-set and evidence
  state with arbitrary subset draws.

  Every positive theorem and constructive refutation is checked directly by Lean's kernel
  on Lean's standard axioms only (propext, Quot.sound, Classical.choice; zero sorryAx or
  custom axioms), with exact statement checks, kernel refusal tests for sorry and broken
  claims, and lockstep replay of the counterexample traces against the Clojure model in
  writ.spec-demo.quint-tendermint."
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
     (rts-invariant-form 'TM.n4f1 'TM.Validity))))

(deftest unbounded-n4-f2-accountability-is-kernel-checked
  (is (= :ok (kp/check-all!)))
  (testing "n4_f2 Accountability holds over unbounded rounds with full evidence state and arbitrary subset draws"
    (assert-kernel-theorem!
     "TM.n4f2_accountability"
     '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla)
                          (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s))))))

(deftest false-twins-are-refuted-constructively-in-the-kernel
  (is (= :ok (kp/check-all!)))
  (testing "n4_f2 Agreement is constructively refuted (6-step reachable fork trace, 0 axioms)"
    (let [ax (assert-kernel-theorem!
              "TM.n4f2_not_agreement"
              (list 'Not (rts-invariant-form 'TM.n4f2Tla 'TM.Agreement)))]
      (is (empty? ax))))
  (testing ".qnt buggy OnRoundCatchup is constructively refuted for EvSubMsgs (1-step trace, 0 axioms)"
    (let [ax (assert-kernel-theorem!
              "TM.qnt_bug_breaks_ev_sub_msgs"
              '(Not (Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                                        (fn [_ :- Unit, s :- TM.State] (TM.EvSubMsgs s)))))]
      (is (empty? ax))))
  (testing ".qnt buggy OnQuorumOfNilPrevotes is constructively refuted for LockInv (8-step trace, 0 axioms)"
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
  (testing "applying the n4_f1 Agreement lemma to n4_f2 is refused by the kernel"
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
      (is (nil? (rch/statement "TM.bad_n4f2_agreement"))))))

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

(defn- clj-typed-inv?
  "Clojure mirror of TM.TypedInv (EvSubMsgs + LockInv + DecisionInv + NoCorrEquiv)."
  [m s]
  (let [ev-pc-quorum? (fn [r v]
                        (>= (count (set (for [msg (:evidence-precommit s)
                                              :when (and (= r (:round msg)) (= v (:id msg)))]
                                          (:src msg))))
                            (t/threshold2 m)))]
    (and (ev-sub-msgs? s)
         (every? (fn [p]
                   (let [rp (get-in s [:round p])
                         stp (get-in s [:step p])
                         lr (get-in s [:locked-round p])
                         lv (get-in s [:locked-value p])
                         dp (get-in s [:decision p])]
                     (and (if (= lr t/nil-round)
                            (= lv t/nil-value)
                            (and (<= lr rp)
                                 (or (not (contains? #{"propose" "prevote"} stp)) (< lr rp))
                                 (t/valid? m lv)
                                 (ev-polka? m s lr lv)))
                          (or (= dp t/nil-value)
                              (and (t/valid? m dp)
                                   (some #(ev-pc-quorum? % dp) (t/rounds m)))))))
                 (:corr m)))))

(defn- replay-n4f2-fork [m]
  (let [s0 (t/full-init m)
        pr3 (get-in s0 [:msgs-propose 3])]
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
    (t/on-round-catchup m s0 "p1" 1 #{} pv1 #{})))

(defn- advance-timeout-round [m s r]
  (let [prop ((:proposer m) r)
        others (sort (disj (:corr m) prop))
        s1 (reduce (fn [st p] (t/on-timeout-propose m st p)) s others)
        pv (get-in s1 [:msgs-prevote r])
        s2 (reduce (fn [st p] (t/upon-quorum-of-prevotes-any m st p pv)) s1 others)
        pc (get-in s2 [:msgs-precommit r])]
    (reduce (fn [st p] (t/upon-quorum-of-precommits-any m st p pc)) s2 (sort (:corr m)))))

(defn- replay-bug-nil-prevotes [m]
  (let [s0 (t/full-init m)
        ;; Round 0: p1 locks v0 on polka {p1, p2, p4}; p2, p3 precommit nil;
        ;; all three advance to round 1 on precommits {p2(nil), p3(nil), p4(v1)} (no round-0 v0!)
        s1 (-> s0
               (#(t/insert-proposal m % "p1" "v0"))
               (#(t/upon-proposal-in-propose m % "p1" "v0"))
               (#(t/upon-proposal-in-propose m % "p2" "v0"))
               (#(t/on-timeout-propose m % "p3"))
               (#(t/upon-proposal-in-prevote-or-commit-and-prevote m % "p1" "v0" t/nil-round)))
        pv0 (get-in s1 [:msgs-prevote 0])
        s2 (reduce (fn [st p] (t/upon-quorum-of-prevotes-any m st p pv0)) s1 ["p2" "p3"])
        pc0 #{{:src "p2" :round 0 :id t/nil-value}
              {:src "p3" :round 0 :id t/nil-value}
              {:src "p4" :round 0 :id "v1"}}
        s3 (reduce (fn [st p] (t/upon-quorum-of-precommits-any m st p pc0)) s2 ["p1" "p2" "p3"])
        ;; Rounds 1 and 2: advance all three to round 3 (proposer p4), where all three time out
        s4 (-> s3
               (#(advance-timeout-round m % 1))
               (#(advance-timeout-round m % 2)))]
    (-> (reduce (fn [st p] (t/on-timeout-propose m st p)) s4 ["p1" "p2" "p3"])
        (#(t/on-quorum-of-nil-prevotes m % "p1")))))

(deftest clojure-model-matches-kernel-counterexamples
  (testing "6-step n4_f2 fork trace breaks Agreement while preserving TypedInv and Accountability"
    (let [s6 (replay-n4f2-fork n4-f2-tla)]
      (is (some? s6))
      (is (= {"p1" "v0" "p2" "v1"} (:decision s6)))
      (is (not (t/agreement? n4-f2-tla s6)))
      (is (clj-typed-inv? n4-f2-tla s6))
      (is (t/accountability? n4-f2-tla s6))
      (is (every? #(t/equivocation-by? s6 %) ["p3" "p4"]))))
  (testing "1-step OnRoundCatchup breaks EvSubMsgs in .qnt but preserves it under TLA+ evidence"
    (let [qnt-s1 (replay-bug-catchup t/n4-f2)
          tla-s1 (replay-bug-catchup n4-f2-tla)]
      (is (some? qnt-s1))
      (is (not (ev-sub-msgs? qnt-s1)))
      (is (some? tla-s1))
      (is (ev-sub-msgs? tla-s1))
      (is (clj-typed-inv? n4-f2-tla tla-s1))))
  (testing "8-step OnQuorumOfNilPrevotes wipes locked polka in .qnt but preserves LockInv under TLA+"
    (let [qnt-s8 (replay-bug-nil-prevotes t/n4-f1)
          tla-s8 (replay-bug-nil-prevotes n4-f1-tla)]
      (is (some? qnt-s8))
      (is (= 0 (get-in qnt-s8 [:locked-round "p1"])))
      (is (= "v0" (get-in qnt-s8 [:locked-value "p1"])))
      (is (not (ev-polka? t/n4-f1 qnt-s8 0 "v0")))
      (is (not (clj-typed-inv? t/n4-f1 qnt-s8)))
      (is (some? tla-s8))
      (is (ev-polka? n4-f1-tla tla-s8 0 "v0"))
      (is (clj-typed-inv? n4-f1-tla tla-s8)))))
