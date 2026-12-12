(ns writ.spec-demo.classic-tpc
  "quint's examples/classic/distributed/TwoPhaseCommit/two_phase_commit.qnt (Apache-2.0,
  Copyright 2022 Informal Systems), after Lamport's TwoPhase.tla, at two_phase_commit_3: the
  state {:stages {p stage} :coordinator stage :votes #{p} :messages #{msg}}, each action a
  guard and an effect.  A message is :abort, :commit or [:prepared p].")

(def participants #{:p1 :p2 :p3})

(defn- init
  "quint's `init`."
  [_]
  [:ready {:stages {:p1 :working :p2 :working :p3 :working} :coordinator :working :votes #{} :messages #{}}])

;; the coordinator

(defn can-receive-vote? [s p] (and (= :working (:coordinator s)) (contains? (:messages s) [:prepared p])))
(defn receive-vote [s p] (update s :votes conj p))

(defn can-decide-commit? [s] (and (= :working (:coordinator s)) (= participants (:votes s))))
(defn decide-commit [s] (-> s (assoc :coordinator :committed) (update :messages conj :commit)))

(defn can-decide-abort? [s] (= :working (:coordinator s)))
(defn decide-abort [s] (-> s (assoc :coordinator :aborted) (update :messages conj :abort)))

;; the participants

(defn can-prepare? [s p] (= :working (get-in s [:stages p])))
(defn prepare [s p] (-> s (assoc-in [:stages p] :prepared) (update :messages conj [:prepared p])))

(defn can-abort? [s p] (or (= :working (get-in s [:stages p])) (contains? (:messages s) :abort)))
(defn abort [s p] (assoc-in s [:stages p] :aborted))

(defn can-commit? [s _] (contains? (:messages s) :commit))
(defn commit [s p] (assoc-in s [:stages p] :committed))
