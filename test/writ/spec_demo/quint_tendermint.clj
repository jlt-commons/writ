(ns writ.spec-demo.quint-tendermint
  "quint's examples/cosmos/tendermint (Apache-2.0, Copyright 2019-2023 Informal Systems):
  Tendermint.qnt, TendermintTest.qnt and TendermintModels.qnt, one-shot Tendermint
  consensus tuned for fork accountability, at the instances n4_f1, n4_f2 and n5_f2.

  An instance is a map of the .qnt's constants (:corr :faulty :n :t :valid-values
  :invalid-values :max-round :proposer).  A state holds quint's vars by name: :round :step
  :decision :locked-value :locked-round :valid-value :valid-round, each {proc _} over Corr;
  :msgs-propose :msgs-prevote :msgs-precommit, each {round #{msg}}; :evidence-propose
  :evidence-prevote :evidence-precommit, sets of messages; and :fired-action.  A propose
  message is {:src :round :proposal :valid-round}, a prevote or precommit {:src :round :id}.

  Each action is a fn of the instance, the state and the action's parameters, giving the
  next state or nil where a guard is false: the .qnt's `all { guard, ..., x' = e }` with
  every unchanged var carried over."
  (:require [clojure.set :as set]))

;; --- module TendermintModels ---------------------------------------------------------------

(def ^:private proposer {0 "p1" 1 "p2" 2 "p3" 3 "p4" 4 "p1"})

(def n4-f1
  {:corr #{"p1" "p2" "p3"} :faulty #{"p4"} :n 4 :t 1 :valid-values #{"v0" "v1"}
   :invalid-values #{"v2"} :max-round 4 :proposer proposer})

(def n4-f2
  {:corr #{"p1" "p2"} :faulty #{"p3" "p4"} :n 4 :t 1 :valid-values #{"v0" "v1"}
   :invalid-values #{"v2"} :max-round 4 :proposer proposer})

(def n5-f2
  {:corr #{"p1" "p2" "p3"} :faulty #{"p4" "p5"} :n 5 :t 1 :valid-values #{"v0" "v1"}
   :invalid-values #{"v2"} :max-round 4 :proposer proposer})

(def n5-f2-tla
  "n5_f2 with the evidence updates of the TLA+ original (TendermintAcc005.tla), where the
  .qnt's OnQuorumOfNilPrevotes and OnRoundCatchup differ from it."
  (assoc n5-f2 :tla-evidence true))

;; --- module Tendermint: definitions --------------------------------------------------------

(def nil-round -1)
(def nil-value "None")

(defn all-procs [m] (set/union (:corr m) (:faulty m)))
(defn rounds [m] (set (range 0 (inc (:max-round m)))))
(defn rounds-or-nil [m] (conj (rounds m) nil-round))
(defn values [m] (set/union (:valid-values m) (:invalid-values m)))
(defn valid? [m v] (contains? (:valid-values m) v))
(defn threshold1 [m] (inc (:t m)))
(defn threshold2 [m] (inc (* 2 (:t m))))

(defn- for-corr [m v] (into {} (for [p (:corr m)] [p v])))

(defn faulty-proposals [m]
  (set (for [r (rounds m) p (:faulty m) v (values m) vr (rounds-or-nil m)]
         {:src p :round r :proposal v :valid-round vr})))

(defn faulty-pres [m]
  (set (for [r (rounds m) p (:faulty m) v (values m)] {:src p :round r :id v})))

(defn- by-round [m msgs] (into {} (for [r (rounds m)] [r (set (filter #(= r (:round %)) msgs))])))

(defn init-state
  "Init, its three nondets drawn: the faulty proposals, prevotes and precommits."
  [m proposals prevotes precommits]
  {:round (for-corr m 0) :step (for-corr m "propose") :decision (for-corr m nil-value)
   :locked-value (for-corr m nil-value) :locked-round (for-corr m nil-round)
   :valid-value (for-corr m nil-value) :valid-round (for-corr m nil-round)
   :msgs-propose (by-round m proposals) :msgs-prevote (by-round m prevotes)
   :msgs-precommit (by-round m precommits)
   :evidence-propose #{} :evidence-prevote #{} :evidence-precommit #{}
   :fired-action "Init"})

(defn full-init
  "Init with every faulty message drawn."
  [m]
  (init-state m (faulty-proposals m) (faulty-pres m) (faulty-pres m)))

;; --- message passing -----------------------------------------------------------------------

(defn- broadcast
  "msg added to var k's messages of its round, a set (none yet or nil, the empty set: (fnil conj #{}))."
  [s k msg]
  (let [by (get s k) r (:round msg)]
    (assoc s k (assoc by r (conj (or (get by r) #{}) msg)))))

(defn rounds-above
  "OnRoundCatchup's draw of r: the rounds above p's."
  [m s p]
  (set (filter #(> % (get-in s [:round p])) (rounds m))))

(defn- src-set [msgs] (set (map :src msgs)))

(defn- round-of [s p] (get-in s [:round p]))
(defn- step-of [s p] (get-in s [:step p]))

;; --- transitions ---------------------------------------------------------------------------

(defn start-round [s p r]
  (when (not= "decided" (step-of s p))
    (-> s (assoc-in [:round p] r) (assoc-in [:step p] "propose"))))

(defn insert-proposal [m s p v]
  (let [r (round-of s p)]
    (when (and (= p ((:proposer m) r))
               (= "propose" (step-of s p))
               (every? #(not= p (:src %)) (get-in s [:msgs-propose r])))
      (let [vv (get-in s [:valid-value p])
            proposal (if (= vv nil-value) v vv)]
        (-> s
            (broadcast :msgs-propose {:src p :round r :proposal proposal
                                      :valid-round (get-in s [:valid-round p])})
            (assoc :fired-action "InsertProposal"))))))

(defn upon-proposal-in-propose [m s p v]
  (let [r (round-of s p)
        msg {:src ((:proposer m) r) :round r :proposal v :valid-round nil-round}
        mid (if (and (valid? m v) (or (= nil-round (get-in s [:locked-round p]))
                                      (= v (get-in s [:locked-value p]))))
              v nil-value)]
    (when (and (= "propose" (step-of s p))
               (contains? (get-in s [:msgs-propose r]) msg))
      (-> s
          (update :evidence-propose conj msg)
          (broadcast :msgs-prevote {:src p :round r :id mid})
          (assoc-in [:step p] "prevote")
          (assoc :fired-action "UponProposalInPropose")))))

(defn upon-proposal-in-propose-and-prevote [m s p v vr]
  (let [r (round-of s p)
        msg {:src ((:proposer m) r) :round r :proposal v :valid-round vr}
        pv (set (filter #(= v (:id %)) (get-in s [:msgs-prevote vr])))
        mid (if (and (valid? m v) (or (<= (get-in s [:locked-round p]) vr)
                                      (= v (get-in s [:locked-value p]))))
              v nil-value)]
    (when (and (= "propose" (step-of s p))
               (<= 0 vr) (< vr r)
               (contains? (get-in s [:msgs-propose r]) msg)
               (>= (count pv) (threshold2 m)))
      (-> s
          (update :evidence-prevote set/union pv)
          (update :evidence-propose conj msg)
          (broadcast :msgs-prevote {:src p :round r :id mid})
          (assoc-in [:step p] "prevote")
          (assoc :fired-action "UponProposalInProposeAndPrevote")))))

(defn upon-quorum-of-prevotes-any [m s p evidence]
  (when (and (= "prevote" (step-of s p))
             (>= (count (src-set evidence)) (threshold2 m)))
    (-> s
        (update :evidence-prevote set/union evidence)
        (broadcast :msgs-precommit {:src p :round (round-of s p) :id nil-value})
        (assoc-in [:step p] "precommit")
        (assoc :fired-action "UponQuorumOfPrevotesAny"))))

(defn upon-proposal-in-prevote-or-commit-and-prevote [m s p v vr]
  (let [r (round-of s p)
        msg {:src ((:proposer m) r) :round r :proposal v :valid-round vr}
        pv (set (filter #(= v (:id %)) (get-in s [:msgs-prevote r])))]
    (when (and (contains? #{"prevote" "precommit"} (step-of s p))
               (contains? (get-in s [:msgs-propose r]) msg)
               (>= (count pv) (threshold2 m)))
      (-> (if (= "prevote" (step-of s p))
            (-> s
                (assoc-in [:locked-value p] v)
                (assoc-in [:locked-round p] r)
                (broadcast :msgs-precommit {:src p :round r :id v})
                (assoc-in [:step p] "precommit"))
            s)
          (update :evidence-propose conj msg)
          (update :evidence-prevote set/union pv)
          (assoc-in [:valid-value p] v)
          (assoc-in [:valid-round p] r)
          (assoc :fired-action "UponProposalInPrevoteOrCommitAndPrevote")))))

(defn upon-quorum-of-precommits-any [m s p evidence]
  (let [r (inc (round-of s p))]
    (when (and (>= (count (src-set evidence)) (threshold2 m))
               (contains? (rounds m) r))
      (some-> (start-round s p r)
              (update :evidence-precommit set/union evidence)
              (assoc :fired-action "UponQuorumOfPrecommitsAny")))))

(defn upon-proposal-in-precommit-no-decision [m s p v r vr]
  (let [msg {:src ((:proposer m) r) :round r :proposal v :valid-round vr}
        pv (set (filter #(= v (:id %)) (get-in s [:msgs-precommit r])))]
    (when (and (= nil-value (get-in s [:decision p]))
               (contains? (get-in s [:msgs-propose r]) msg)
               (>= (count pv) (threshold2 m)))
      (-> s
          (update :evidence-propose conj msg)
          (update :evidence-precommit set/union pv)
          (assoc-in [:decision p] v)
          (assoc-in [:step p] "decided")
          (assoc :fired-action "UponProposalInPrecommitNoDecision")))))

(defn on-timeout-propose [m s p]
  (let [r (round-of s p)]
    (when (and (= "propose" (step-of s p)) (not= p ((:proposer m) r)))
      (-> s
          (broadcast :msgs-prevote {:src p :round r :id nil-value})
          (assoc-in [:step p] "prevote")
          (assoc :fired-action "OnTimeoutPropose")))))

(defn on-quorum-of-nil-prevotes
  "OnQuorumOfNilPrevotes.  As the .qnt has it, evidencePrevote' is PV with evidencePrecommit;
  the TLA+ original, TendermintAcc005.tla, unions PV with evidencePrevote, as this does at
  an instance with :tla-evidence true."
  [m s p]
  (let [r (round-of s p)
        pv (set (filter #(= nil-value (:id %)) (get-in s [:msgs-prevote r])))]
    (when (and (= "prevote" (step-of s p))
               (>= (count pv) (threshold2 m)))
      (-> s
          (assoc :evidence-prevote (set/union pv (if (:tla-evidence m) (:evidence-prevote s) (:evidence-precommit s))))
          (broadcast :msgs-precommit {:src p :round r :id nil-value})
          (assoc-in [:step p] "precommit")
          (assoc :fired-action "OnQuorumOfNilPrevotes")))))

(defn on-round-catchup
  "OnRoundCatchup, its nondets r, EvPropose, EvPrevote and EvPrecommit drawn.  As the .qnt
  has it, evidencePrecommit' is EvPrevote with evidencePrecommit; the TLA+ original unions
  EvPrecommit, as this does at an instance with :tla-evidence true."
  [m s p r ev-propose ev-prevote ev-precommit]
  (when (and (< (round-of s p) (:max-round m))
             (contains? (rounds m) r) (> r (round-of s p))
             (>= (count (set/union (src-set ev-propose) (src-set ev-prevote) (src-set ev-precommit)))
                 (threshold1 m)))
    (some-> (start-round s p r)
            (update :evidence-propose set/union ev-propose)
            (update :evidence-prevote set/union ev-prevote)
            (assoc :evidence-precommit (set/union (if (:tla-evidence m) ev-precommit ev-prevote) (:evidence-precommit s)))
            (assoc :fired-action "OnRoundCatchup"))))

;; --- Next ----------------------------------------------------------------------------------

(defn subsets [xs] (reduce (fn [ss x] (into ss (map #(conj % x) ss))) [#{}] (sort-by pr-str xs)))

(defn next-states
  "Next's states from s, every nondet drawn as the .qnt draws it (the powersets in full)."
  [m s]
  (set
   (for [p (sort (:corr m))
         s' (concat
             (for [v (:valid-values m)] (insert-proposal m s p v))
             (for [v (values m)] (upon-proposal-in-propose m s p v))
             (for [v (values m) vr (rounds m)] (upon-proposal-in-propose-and-prevote m s p v vr))
             (for [e (subsets (get-in s [:msgs-prevote (round-of s p)]))] (upon-quorum-of-prevotes-any m s p e))
             (for [v (:valid-values m) vr (rounds-or-nil m)] (upon-proposal-in-prevote-or-commit-and-prevote m s p v vr))
             (for [e (subsets (get-in s [:msgs-precommit (round-of s p)]))] (upon-quorum-of-precommits-any m s p e))
             (for [v (:valid-values m) r (rounds m) vr (rounds-or-nil m)]
               (upon-proposal-in-precommit-no-decision m s p v r vr))
             [(on-timeout-propose m s p) (on-quorum-of-nil-prevotes m s p)]
             (for [r (rounds m) :when (> r (round-of s p))
                   a (subsets (get-in s [:msgs-propose r]))
                   b (subsets (get-in s [:msgs-prevote r]))
                   c (subsets (get-in s [:msgs-precommit r]))]
               (on-round-catchup m s p r a b c)))
         :when s']
     s')))

;; --- fork scenarios ------------------------------------------------------------------------

(defn- equivocation-in? [p msgs]
  (let [mine (filter #(= p (:src %)) msgs)]
    (boolean (some (fn [[_ ms]] (> (count ms) 1)) (group-by :round mine)))))

(defn equivocation-by? [s p]
  (or (equivocation-in? p (:evidence-propose s))
      (equivocation-in? p (:evidence-prevote s))
      (equivocation-in? p (:evidence-precommit s))))

(defn amnesia-by? [m s p]
  (boolean
   (some true?
         (for [r1 (rounds m) r2 (rounds m) :when (< r1 r2)
               v1 (:valid-values m) v2 (:valid-values m) :when (not= v1 v2)]
           (and (contains? (:evidence-precommit s) {:src p :round r1 :id v1})
                (contains? (:evidence-prevote s) {:src p :round r2 :id v2})
                (every? (fn [r] (< (count (filter #(and (= r (:round %)) (= v2 (:id %))) (:evidence-prevote s)))
                                   (threshold2 m)))
                        (filter #(and (<= r1 %) (< % r2)) (rounds m))))))))

;; --- properties ----------------------------------------------------------------------------

(defn agreement? [m s]
  (every? (fn [[p q]] (let [dp (get-in s [:decision p]) dq (get-in s [:decision q])]
                        (or (= nil-value dp) (= nil-value dq) (= dp dq))))
          (for [p (:corr m) q (:corr m)] [p q])))

(defn validity? [m s]
  (every? #(contains? (conj (:valid-values m) nil-value) (get-in s [:decision %])) (:corr m)))

(defn accountability? [m s]
  (or (agreement? m s)
      (boolean (some (fn [d] (and (>= (count d) (threshold1 m))
                                  (every? #(or (equivocation-by? s %) (amnesia-by? m s %)) d)))
                     (subsets (:faulty m))))))

(defn amnesia? [m s] (boolean (some #(amnesia-by? m s %) (:faulty m))))
(defn equivocation? [m s] (boolean (some #(equivocation-by? s %) (:faulty m))))

(defn decided-agreement? [m s]
  (boolean (some (fn [[p q]] (let [dp (get-in s [:decision p]) dq (get-in s [:decision q])]
                               (and (not= p q) (not= nil-value dp) (not= nil-value dq) (= dp dq))))
                 (for [p (:corr m) q (:corr m)] [p q]))))

(defn undecided-in-max-round? [m s]
  (and (every? #(= (:max-round m) (round-of s %)) (:corr m))
       (not (every? #(not= nil-value (get-in s [:decision %])) (:corr m)))))

;; --- the reduced system --------------------------------------------------------------------

(defn project
  "s without the vars no guard reads: the evidence and fired_action.  Agreement and Validity
  read neither, nor does any action's guard or any other var's update, so the steps of s
  and of (project s) agree on every other var."
  [s]
  (dissoc s :evidence-propose :evidence-prevote :evidence-precommit :fired-action))

(defn prevotes-now "msgsPrevote at p's round." [s p] (get-in s [:msgs-prevote (get-in s [:round p])]))
(defn precommits-now "msgsPrecommit at p's round." [s p] (get-in s [:msgs-precommit (get-in s [:round p])]))

(defn catchup-full
  "OnRoundCatchup to r with each of its evidence draws the whole of round r's messages:
  the guard counts their senders, which the whole set maximises, and the draws go only to
  the evidence."
  [m s p r]
  (on-round-catchup m s p r (get-in s [:msgs-propose r]) (get-in s [:msgs-prevote r])
                    (get-in s [:msgs-precommit r])))

(def next-actions
  "Next's actions by name: each its fn, and its draws at p in s, every value of each of its
  nondets as Next draws them (the evidence draws the whole set, as reduced)."
  {:insert-proposal [insert-proposal (fn [m _ _] (for [v (sort (:valid-values m))] [v]))]
   :upon-proposal-in-propose [upon-proposal-in-propose (fn [m _ _] (for [v (sort (values m))] [v]))]
   :upon-proposal-in-propose-and-prevote
   [upon-proposal-in-propose-and-prevote (fn [m _ _] (for [v (sort (values m)) vr (sort (rounds m))] [v vr]))]
   :upon-quorum-of-prevotes-any [(fn [m s p] (upon-quorum-of-prevotes-any m s p (prevotes-now s p))) (fn [_ _ _] [[]])]
   :upon-proposal-in-prevote-or-commit-and-prevote
   [upon-proposal-in-prevote-or-commit-and-prevote
    (fn [m _ _] (for [v (sort (:valid-values m)) vr (sort (rounds-or-nil m))] [v vr]))]
   :upon-quorum-of-precommits-any [(fn [m s p] (upon-quorum-of-precommits-any m s p (precommits-now s p))) (fn [_ _ _] [[]])]
   :upon-proposal-in-precommit-no-decision
   [upon-proposal-in-precommit-no-decision
    (fn [m _ _] (for [v (sort (:valid-values m)) r (sort (rounds m)) vr (sort (rounds-or-nil m))] [v r vr]))]
   :on-timeout-propose [on-timeout-propose (fn [_ _ _] [[]])]
   :on-quorum-of-nil-prevotes [on-quorum-of-nil-prevotes (fn [_ _ _] [[]])]
   :on-round-catchup
   [catchup-full (fn [m _ _] (for [r (sort (rounds m))] [r]))]})

(defn take-action
  "Action a of Next at p in s with the draws args, projected; nil where a guard is false."
  [m a s p args]
  (let [[f] (get next-actions a)] (some-> (apply f m s p args) project)))

(defn enabled-draws
  "The draws of action a at p in s it is enabled at, in Next's order."
  [m a s p]
  (let [[_ draws] (get next-actions a)] (vec (filter #(take-action m a s p %) (draws m s p)))))

(defn reduced-next-states
  "Next's projected states from projected s, each evidence draw the whole set."
  [m s]
  (set
   (for [p (sort (:corr m))
         s' (concat
             (for [v (:valid-values m)] (insert-proposal m s p v))
             (for [v (values m)] (upon-proposal-in-propose m s p v))
             (for [v (values m) vr (rounds m)] (upon-proposal-in-propose-and-prevote m s p v vr))
             [(upon-quorum-of-prevotes-any m s p (prevotes-now s p))]
             (for [v (:valid-values m) vr (rounds-or-nil m)] (upon-proposal-in-prevote-or-commit-and-prevote m s p v vr))
             [(upon-quorum-of-precommits-any m s p (precommits-now s p))]
             (for [v (:valid-values m) r (rounds m) vr (rounds-or-nil m)]
               (upon-proposal-in-precommit-no-decision m s p v r vr))
             [(on-timeout-propose m s p) (on-quorum-of-nil-prevotes m s p)]
             (for [r (rounds m)] (catchup-full m s p r)))
         :when s']
     (project s'))))

(defn only-in-round?
  "A state constraint for a search for a fork: each correct process of ps is either where
  Init left it, in round 0 at step propose, or in round r; the others (idle) are where Init
  left them, round 0, step propose, nothing locked.  A run the search finds under it is a
  run of the spec."
  [r ps idle s]
  (and (every? (fn [p] (or (= r (get-in s [:round p]))
                           (and (= 0 (get-in s [:round p])) (= "propose" (get-in s [:step p])))))
               ps)
       (every? (fn [p] (and (= 0 (get-in s [:round p])) (= "propose" (get-in s [:step p]))
                            (= nil-round (get-in s [:locked-round p]))))
               idle)))

(defn- init
  "The behaviour spec's first step: ready, to Init."
  [_]
  [:ready {}])
