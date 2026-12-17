(ns writ.spec-demo.classic-tpc-inv-spec
  "quint's lean/Tests/TwoPhaseCommitSteps.lean (Apache-2.0, Copyright 2022 Informal
  Systems): two_phase_commit's consistency proved by reachable induction, the step's
  invariant Inv being consistency and the nine facts that make it inductive, each stated
  over one state.  The participants are two_phase_commit_3's; Lean's proof is for every
  set of them."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.classic-tpc-steps :as tpc]))

(spec writ.spec-demo.classic-tpc-steps
  "Commit a transaction over three participants, or abort it."
  {:in {} :out {}})

(refine RM (Or :p1 :p2 :p3))
(refine Stage (Or :working :prepared :committed :aborted))
(refine Msg (Or :abort :commit :p1 :p2 :p3))
;; stageDomain: the keys of stages are the participants, and no others
(refine Stages (Closed {:p1 Stage, :p2 Stage, :p3 Stage}))

(graph
  init   {:ready system}
  system {:prepares system, :aborts system, :commits system,
          :decides-on-commit system, :decides-on-abort system, :receives-vote system})

(ann system [{:stages Stages, :coordinator Stage, :votes (Set RM), :messages (Set Msg)} -> Any])

(on system {:with {p tpc/participants}}
  {:prepares {:when (fn [s {:keys [p]}] (tpc/can-prepare? s p)) :by (fn [s {:keys [p]}] (tpc/prepare s p))}
   :aborts   {:when (fn [s {:keys [p]}] (tpc/can-abort? s p))   :by (fn [s {:keys [p]}] (tpc/abort s p))}
   :commits  {:when (fn [s {:keys [p]}] (tpc/can-commit? s p))  :by (fn [s {:keys [p]}] (tpc/commit s p))}})

(on system
  {:decides-on-commit {:when (fn [s] (tpc/can-decide-commit? s)) :by (fn [s] (tpc/decide-commit s))}
   :decides-on-abort  {:when (fn [s] (tpc/can-decide-abort? s))  :by (fn [s] (tpc/decide-abort s))}})

(on system {:with {p tpc/participants}}
  {:receives-vote {:when (fn [s {:keys [p]}] (tpc/can-receive-vote? s p)) :by (fn [s {:keys [p]}] (tpc/receive-vote s p))}})

;; Inv of TwoPhaseCommitSteps.lean, a fact per field (stageDomain is the type Stages)

(def ^:private ps tpc/participants)

(defn consistent
  "consistency: no participant committed while another aborted."
  [{:keys [stages]}]
  (every? (fn [p] (every? (fn [q] (not (and (= :committed (get stages p)) (= :aborted (get stages q))))) ps)) ps))

(defn votes-subset [{:keys [votes]}] (every? (fn [p] (contains? ps p)) votes))
(defn votes-sent [{:keys [votes messages]}] (every? (fn [p] (contains? messages p)) votes))
(defn sent-not-working [{:keys [stages messages]}]
  (every? (fn [p] (or (not (contains? messages p)) (not= :working (get stages p)))) ps))
(defn commit-msg [{:keys [coordinator messages]}] (= (contains? messages :commit) (= :committed coordinator)))
(defn abort-msg [{:keys [coordinator messages]}] (= (contains? messages :abort) (= :aborted coordinator)))
(defn commit-has-all-votes [{:keys [coordinator votes]}]
  (or (not= :committed coordinator) (every? (fn [p] (contains? votes p)) ps)))
(defn committed-needs-msg [{:keys [stages messages]}]
  (every? (fn [p] (or (not= :committed (get stages p)) (contains? messages :commit))) ps))
(defn aborted-prepared [{:keys [stages messages]}]
  (every? (fn [p] (or (not (and (= :aborted (get stages p)) (contains? messages p)))
                      (contains? messages :abort)))
          ps))

(defn inv [s]
  (and (consistent s) (votes-subset s) (votes-sent s) (sent-not-working s) (commit-msg s) (abort-msg s)
       (commit-has-all-votes s) (committed-needs-msg s) (aborted-prepared s)))

(invariant agreement {system (fn [s] (inv s))})

;; consistency_holds: Inv gives it
(invariant consistency {system (fn [s] (consistent s))} :by [agreement])
