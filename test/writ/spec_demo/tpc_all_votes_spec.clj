(ns writ.spec-demo.tpc-all-votes-spec
  "A law whose hypothesis a generated state seldom meets: two_phase_commit's Inv with
  every vote in, about one state in 65000.  No trial meets it, so the law stands only on
  the solver's witness of the hypothesis, which has to spell out the votes and the
  messages, two sets of keywords (writ-c7d.108)."
  (:require [writ.spec :refer [spec ann law refine]]))

(spec writ.spec-demo.classic-tpc-steps {:test false})

(refine RM (Or :p1 :p2 :p3))
(refine Stage (Or :working :prepared :committed :aborted))
(refine Msg (Or :abort :commit :p1 :p2 :p3))
(refine Stages (Closed {:p1 Stage, :p2 Stage, :p3 Stage}))

;; two_phase_commit's Inv, as classic-tpc-inv-spec states it

(def ^:private ps #{:p1 :p2 :p3})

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

(ann can-decide-commit? [{:stages Stages, :coordinator Stage, :votes (Set RM), :messages (Set Msg)} -> Bool])

(law all-votes-in-lets-the-coordinator-commit
  (forall [s {:stages Stages, :coordinator Stage, :votes (Set RM), :messages (Set Msg)}]
    (=> (and (inv s) (= :working (:coordinator s)) (= 3 (count (:votes s))))
        (can-decide-commit? s))))
