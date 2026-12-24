(ns writ.spec-demo.quint-tendermint-msgset
  "One correct process of quint's Tendermint (examples/cosmos/tendermint, Apache-2.0,
  Copyright 2019-2023 Informal Systems) at a single round, in the shape of the full port's
  state (writ.spec-demo.quint-tendermint): its step and decision, and the prevotes of the
  round as a set of message records {:src :round :id}, the faulty ones drawn into it.  A
  process prevotes a value (UponProposalInPropose's broadcast), or nil on a timeout
  (OnTimeoutPropose), and decides a value once 2t+1 = 3 of the prevotes are for it (the quorum
  UponProposalInPrecommitNoDecision counts, read here off the prevotes).")

(def valid-values #{"v0" "v1"})

(def threshold2 3)

(defn votes-for
  "The prevotes for v, counted as the .qnt counts a quorum's messages."
  [s v]
  (count (filter #(= v (:id %)) (:prevotes s))))

(defn prevote
  "p, at step propose, prevotes v in round 0."
  [s p v]
  (when (= "propose" (:step s))
    (-> s
        (update :prevotes conj {:src p :round 0 :id v})
        (assoc :step "prevote"))))

(defn timeout
  "p, at step propose, prevotes nil in round 0."
  [s p]
  (when (= "propose" (:step s))
    (-> s
        (update :prevotes conj {:src p :round 0 :id "None"})
        (assoc :step "prevote"))))

(defn decide
  "Decide valid value v on a quorum of its prevotes."
  [s v]
  (when (and (= "None" (:decision s))
             (contains? valid-values v)
             (>= (votes-for s v) threshold2))
    (assoc s :decision v :step "decided")))

(defn validity? [s] (contains? (conj valid-values "None") (:decision s)))

(defn round-0? [s] (every? #(= 0 (:round %)) (:prevotes s)))

(defn- init
  [_]
  [:ready {:step "propose" :decision "None"
           :prevotes #{{:src "p4" :round 0 :id "v0"} {:src "p4" :round 0 :id "v1"}}}])
