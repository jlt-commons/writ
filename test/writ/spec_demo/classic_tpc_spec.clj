(ns writ.spec-demo.classic-tpc-spec
  "quint's examples/classic/distributed/TwoPhaseCommit/two_phase_commit.qnt (Apache-2.0,
  Copyright 2022 Informal Systems), main two_phase_commit_3, model checked.  Veil explores
  288 states and finds consistency holds (integration-tests/veil.md); writ 289, the input of
  `init` one more."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.classic-tpc :as tpc]))

(spec writ.spec-demo.classic-tpc
  "Commit a transaction over three participants, or abort it."
  {:in  {}
   :out {}})

(graph
  init   {:ready system}
  system {:prepares system, :aborts system, :commits system,
          :decides-on-commit system, :decides-on-abort system, :receives-vote system})

(on system {:with {p tpc/participants}}
  {:prepares {:when (fn [s {:keys [p]}] (tpc/can-prepare? s p)) :by (fn [s {:keys [p]}] (tpc/prepare s p))}
   :aborts   {:when (fn [s {:keys [p]}] (tpc/can-abort? s p))   :by (fn [s {:keys [p]}] (tpc/abort s p))}
   :commits  {:when (fn [s {:keys [p]}] (tpc/can-commit? s p))  :by (fn [s {:keys [p]}] (tpc/commit s p))}})

(on system
  {:decides-on-commit {:when (fn [s] (tpc/can-decide-commit? s)) :by (fn [s] (tpc/decide-commit s))}
   :decides-on-abort  {:when (fn [s] (tpc/can-decide-abort? s))  :by (fn [s] (tpc/decide-abort s))}})

(on system {:with {p tpc/participants}}
  {:receives-vote {:when (fn [s {:keys [p]}] (tpc/can-receive-vote? s p)) :by (fn [s {:keys [p]}] (tpc/receive-vote s p))}})

;; the invariants

(defn consistent?
  "quint's consistency: no participant committed while another aborted."
  [s]
  (not (and (some #{:committed} (vals (:stages s))) (some #{:aborted} (vals (:stages s))))))

(defn agreement?
  "quint's agreement: consistency and the nine facts that make it inductive."
  [{:keys [stages coordinator votes messages]}]
  (let [ps tpc/participants]
    (and (not (and (some #{:committed} (vals stages)) (some #{:aborted} (vals stages))))
         (= ps (set (keys stages)))
         (every? ps votes)
         (every? #(contains? messages [:prepared %]) votes)
         (every? #(or (not (contains? messages [:prepared %])) (not= :working (stages %))) ps)
         (= (contains? messages :commit) (= :committed coordinator))
         (= (contains? messages :abort) (= :aborted coordinator))
         (or (not= :committed coordinator) (= votes ps))
         (every? #(or (not= :committed (stages %)) (contains? messages :commit)) ps)
         (every? #(or (not (and (= :aborted (stages %)) (contains? messages [:prepared %])))
                      (contains? messages :abort))
                 ps))))

(invariant consistency {system (fn [s] (consistent? s))})

(invariant agreement {system (fn [s] (agreement? s))})

(model-check {})
