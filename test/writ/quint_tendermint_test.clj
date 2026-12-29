(ns writ.quint-tendermint-test
  "quint's examples/cosmos/tendermint (Apache-2.0, Copyright 2019-2023 Informal Systems):
  TendermintModels.qnt's n4_f1, n4_f2 and n5_f2, the verdicts of Agreement, Validity and
  Accountability, and TendermintTest's three runs.

  The verdicts expected, and where they come from:
  - n4_f1 Agreement holds: quint's CI checks it to Apalache's default 10 steps, and the
    TLA+ original's directory records Apalache proving it for MC_n4_f1 by the inductive
    invariant TypedInv (tendermint/tendermint spec/light-client/accountability/results/
    001indinv-apalache-unstable.csv, rows 1, 5 and 9).  Here: explicit search checks up to
    8 steps (10 under WRIT_SLOW, and all 372822 states within rounds 0-1), and Lean's
    kernel proves unbounded-round (r : Nat) Agreement for both TLA+ and .qnt via TypedInv
    and core-state simulation (writ.spec-demo.quint-tendermint-kernel-proof).
  - Validity holds at every instance: inductive by test over every state of its type, and
    kernel-proved for unbounded rounds at n4_f1 under both TLA+ and .qnt.
  - Accountability at n4_f1 is Agreement (1 faulty process, 2 needed to be detected).
  - n4_f2 and n5_f2 Agreement is violated: a third or more faulty (the README's Scenario 1;
    the .qnt's observations, which Apalache finds at n4_f2).  Here: found by the explicit
    search (EDN traces) for both n4_f2 and n5_f2, and at n4_f2 also constructively refuted
    with 0 axioms in Lean's kernel for both TLA+ and .qnt.
  - n4_f2 and n5_f2 Accountability holds for the TLA+ original (the csv's rows 10 and 12).
    The .qnt departs from it: its OnQuorumOfNilPrevotes sets evidencePrevote' to PV with
    evidencePrecommit (forgetting prior prevote evidence), and its OnRoundCatchup unions
    evPrevote into evidencePrecommit.  At n5_f2 (3 correct processes), a nil quorum CAN
    form and a run forks with amnesia by both faulty processes and no evidence of it:
    Accountability is violated (n5-f2-accountability-violated), while the same run with
    the TLA+ evidence updates is accountable.  At n4_f2 (only 2 correct processes, and
    faulty ones send no nil prevotes), no nil-prevote quorum can ever form
    (TM.n4f2_no_nil_quorum), so OnQuorumOfNilPrevotes is unreachable and OnRoundCatchup
    preserves evPrevote <= msgsPrevote and monotonicity of real precommit evidence:
    unbounded-round Accountability holds at n4_f2 for BOTH TLA+ (TM.n4f2_accountability)
    and .qnt (TM.n4f2_qnt_accountability), verified by Lean's kernel over the full
    unprojected evidence state with arbitrary subset draws.

  Then the census behind the search's cuts (quint-tendermint-spec's notes): the projection
  off the evidence, the full faulty Init and the evidence draws change no state the
  invariants read."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [writ.kernel.tc :as ktc]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec-demo.quint-tendermint :as t]
            [writ.spec-demo.quint-tendermint-kernel-proof :as kp]
            [writ.spec-demo.quint-tendermint-qnt-spec]
            [writ.spec-demo.quint-tendermint-spec]
            [writ.spec-demo.quint-tendermint-n4-f2-spec]
            [writ.spec-demo.quint-tendermint-n5-f2-spec]
            [writ.spec-demo.quint-tendermint-validity-spec]))

(defn- check
  "writ's check of spec s.  The laws' searches get 20000 heartbeats: the two laws that fail,
  the spec's deadlock and a witness of OnQuorumOfNilPrevotes at n4_f1, spend all they get."
  [s]
  (spec/check s {:seed 1 :adequacy false :cache false :more-trials false
                 :search {:max-heartbeats 20000}}))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- failed-laws [r] (set (map (comp str :law) (filter #(= :failed (:status %)) (:laws r)))))

;; --- runs given to writ.run, against the .qnt's every draw ----------------------------------

(defn- env-of
  "writ.run's :env for moves [[event params] ..], a param that is a fn given the value there."
  [moves]
  (let [i (atom -1)]
    (fn [{:keys [value]}]
      (when-let [[e ps] (get moves (swap! i inc))]
        [e (into {} (for [[k v] ps] [k (if (fn? v) (v value) v)]))]))))

(defn- qnt-run
  "The states of a run of quint-tendermint-qnt-spec taking moves, after Init's, and what
  writ.run threw where a move is not one the spec takes (or, past the last move, that none
  came)."
  [moves]
  (let [tr (atom nil)
        err (try (run/run 'writ.spec-demo.quint-tendermint-qnt {} {} {:depth 64 :env (env-of moves) :record #(reset! tr %)})
                 nil
                 (catch Exception x (ex-message x)))]
    {:trace @tr
     :error err
     :states (vec (keep #(when (and (= :step (:kind %)) (= 'system (:step %))) (:value %)) (:states @tr)))}))

(defn- init-move
  "Init at instance m, drawing every faulty message (all? true) or none."
  [m all?]
  [:init {:instance m
          :proposals (if all? (t/faulty-proposals m) #{})
          :prevotes (if all? (t/faulty-pres m) #{})
          :precommits (if all? (t/faulty-pres m) #{})}])

(def ^:private complete-run "past the last move" "none came")

(defn- decision-test
  "decisionTest: p1, Proposer(0), proposes v; p1, p2, p3 prevote it, precommit it, decide it."
  [m all? v p2 p3]
  (let [p1 ((:proposer m) 0)]
    (into [(init-move m all?) [:insert-proposal {:p p1 :v v}]]
          (concat (for [p [p1 p2 p3]] [:upon-proposal-in-propose {:p p :v v}])
                  (for [p [p1 p2 p3]] [:upon-proposal-in-prevote-or-commit-and-prevote {:p p :v v :vr t/nil-round}])
                  (for [p [p1 p2 p3]] [:upon-proposal-in-precommit-no-decision {:p p :v v :r 0 :vr t/nil-round}])))))

(defn- corr-only [m msgs] (set (filter #(contains? (:corr m) (:src %)) msgs)))

(defn- timeout-propose-test
  "timeoutProposeTest: p1 proposes v0 and prevotes it, p2 and p3 time out; each precommits on
  the correct processes' prevotes of round 0, then moves on, on their precommits."
  [m all? p2 p3]
  (let [p1 ((:proposer m) 0)
        e-pv #(corr-only m (get-in % [:msgs-prevote 0]))
        e-pc #(corr-only m (get-in % [:msgs-precommit 0]))]
    (into [(init-move m all?) [:insert-proposal {:p p1 :v "v0"}] [:upon-proposal-in-propose {:p p1 :v "v0"}]
           [:on-timeout-propose {:p p2}] [:on-timeout-propose {:p p3}]]
          (concat (for [p [p1 p2 p3]] [:upon-quorum-of-prevotes-any {:p p :evidence e-pv}])
                  (for [p [p1 p2 p3]] [:upon-quorum-of-precommits-any {:p p :evidence e-pc}])))))

(deftest tendermint-test-runs
  (doseq [m [t/n4-f1 t/n4-f2 t/n5-f2] all? [true false]
          :let [p1 ((:proposer m) 0) others (sort (disj (:corr m) p1))]]
    (if (>= (count (:corr m)) 3)
      (do
        (testing "decisionTest: the three decide v, for each v and each order of the other two"
          (doseq [v (sort (:valid-values m)) [p2 p3] [others (reverse others)]]
            (let [{:keys [states error]} (qnt-run (decision-test m all? v p2 p3))]
              (is (= 11 (count states)) (str (:n m) " " error))
              (is (every? #(= v (get-in (last states) [:decision %])) [p1 p2 p3])))))
        (testing "timeoutProposeTest: every correct process reaches round 1"
          (doseq [[p2 p3] [others (reverse others)]]
            (let [{:keys [states error]} (qnt-run (timeout-propose-test m all? p2 p3))]
              (is (= 11 (count states)) error)
              (is (every? #(= 1 (get-in (last states) [:round %])) (:corr m)))))))
      (testing "with fewer than 3 correct processes the two runs are Init alone"
        (is (= 1 (count (:states (qnt-run [(init-move m all?)])))))))
    (testing "noProposeTwiceTest: a correct proposer's second proposal in a round is refused"
      (let [{:keys [states error]} (qnt-run [(init-move m all?) [:insert-proposal {:p p1 :v "v0"}]
                                             [:insert-proposal {:p p1 :v "v1"}]])]
        (is (= 2 (count states)))
        (is (re-find #"its guard does not hold" (str error)))))))

(deftest a-run-the-spec-does-not-take-is-refused
  (let [init (init-move t/n4-f1 true)]
    (testing "a draw from outside its set"
      (is (re-find #"not drawn from its set" (str (:error (qnt-run [init [:insert-proposal {:p "p1" :v "v2"}]]))))))
    (testing "an action whose guard is false: the proposer times out"
      (is (re-find #"guard does not hold" (str (:error (qnt-run [init [:on-timeout-propose {:p "p1"}]]))))))
    (testing "evidence not of the round's messages"
      (is (re-find #"not drawn from its set"
                   (str (:error (qnt-run [init [:on-timeout-propose {:p "p2"}]
                                          [:upon-quorum-of-prevotes-any {:p "p2" :evidence #{{:src "p9" :round 0 :id "v0"}}}]]))))))))

;; --- n4_f1: Agreement, Validity, Accountability ----------------------------------------------

(deftest n4-f1-within-quint's-bound
  (let [r (check 'writ.spec-demo.quint-tendermint-spec)
        mc (:model-check r)]
    (testing "no state within 8 steps of Init breaks Agreement, Validity or Accountability:
              Init and 8 of Next are 10 moves, with :ready and the 2 states before Init"
      (is (= 3209 (:states mc)))
      (is (= {:kind :reached-depth-bound :depth 10} (:termination mc)))
      (doseq [nm '[agreement validity accountability]]
        (is (= :inconclusive (:verdict (inv r nm))) (str nm))))
    (testing "the spec deadlocks once every correct process has decided, as the .qnt says; and
              OnQuorumOfNilPrevotes, which needs a round of three nil prevotes, is past what a
              law's search reaches (a run reaching it: nil-quorum-at-n4-f1)"
      (is (= #{"quint-tendermint#deadlock" "quint-tendermint:system:on-quorum-of-nil-prevotes"} (failed-laws r))
          (:message r)))))

(deftest n4-f1-with-each-action-called-directly
  (require 'writ.spec-demo.quint-tendermint-direct-spec)
  (testing "direct-events, the validity spec's events, search the states next-events do: the
            same 3209 within 8 steps of Init, and no invariant broken"
    (let [r (check 'writ.spec-demo.quint-tendermint-direct-spec)
          mc (:model-check r)]
      (is (= 3209 (:states mc)))
      (is (= {:kind :reached-depth-bound :depth 10} (:termination mc)))
      (doseq [nm '[agreement validity accountability]]
        (is (= :inconclusive (:verdict (inv r nm))) (str nm))))))

(deftest n4-f1-at-quint's-bound
  (when (System/getenv "WRIT_SLOW")
    (require 'writ.spec-demo.quint-tendermint-bound-spec)
    (testing "quint's 10 steps: Init and 10 of Next (about 2 minutes)"
      (let [r (check 'writ.spec-demo.quint-tendermint-bound-spec)]
        (is (= 13251 (:states (:model-check r))))
        (is (= {:kind :reached-depth-bound :depth 12} (:termination (:model-check r))))
        (doseq [nm '[agreement validity accountability]]
          (is (= :inconclusive (:verdict (inv r nm))) (str nm)))))))

(deftest n4-f1-within-rounds-0-and-1
  (when (System/getenv "WRIT_SLOW")
    (require 'writ.spec-demo.quint-tendermint-rounds-spec)
    (testing "every run within rounds 0 and 1, with no step bound, under a 4 GB heap (about 10
              minutes): no state breaks Agreement, Validity or Accountability; inconclusive, as
              the constraint leaves out the moves to round 2 (writ-c7d.167)"
      (let [r (check 'writ.spec-demo.quint-tendermint-rounds-spec)
            mc (:model-check r)]
        (is (= 372822 (:states mc)))
        (is (= {:kind :explored-all-reachable-states} (:termination mc)))
        (doseq [nm '[agreement validity accountability]]
          (is (= :inconclusive (:verdict (inv r nm))) (str nm)))))))

(defn- round-moves
  "Round r at instance m as timeoutProposeTest plays round 0: the proposer proposes v0 and
  prevotes it, the others time out, and each precommits nil and moves on to round r+1."
  [m r]
  (let [p1 ((:proposer m) r)
        others (sort (disj (:corr m) p1))
        e-pv #(corr-only m (get-in % [:msgs-prevote r]))
        e-pc #(corr-only m (get-in % [:msgs-precommit r]))]
    (concat [[:insert-proposal {:p p1 :v "v0"}] [:upon-proposal-in-propose {:p p1 :v "v0"}]]
            (for [p others] [:on-timeout-propose {:p p}])
            (for [p (sort (:corr m))] [:upon-quorum-of-prevotes-any {:p p :evidence e-pv}])
            (for [p (sort (:corr m))] [:upon-quorum-of-precommits-any {:p p :evidence e-pc}]))))

(deftest nil-quorum-at-n4-f1
  (testing "OnQuorumOfNilPrevotes is taken in a run: rounds 0 to 2 as timeoutProposeTest's
            round, then the three time out in round 3, Proposer p4's, and p1 sees the nil quorum"
    (let [{:keys [states error]} (qnt-run (vec (concat [(init-move t/n4-f1 true)]
                                                       (mapcat #(round-moves t/n4-f1 %) [0 1 2])
                                                       (for [p ["p1" "p2" "p3"]] [:on-timeout-propose {:p p}])
                                                       [[:on-quorum-of-nil-prevotes {:p "p1"}]])))]
      (is (= 35 (count states)) error)
      (is (= "precommit" (get-in (last states) [:step "p1"])))
      (is (every? #(= 3 (get-in (last states) [:round %])) ["p1" "p2" "p3"])))))

(deftest validity-inductive
  (let [r (check 'writ.spec-demo.quint-tendermint-validity-spec)]
    (testing "Validity is inductive by test over every state of its type"
      (is (= :tested (:verdict (inv r 'validity)))))
    (testing "and decides-v0, a false law of its shape, is refused at the decision"
      (is (= :not-inductive (:verdict (inv r 'decides-v0))))
      (is (contains? (failed-laws r) "quint-tendermint#invariant:decides-v0:system:upon-proposal-in-precommit-no-decision")))))

;; --- n4_f2 and n5_f2: forks -------------------------------------------------------------------

(defn- qnt-moves
  "The moves of the .qnt that the search's trace t took, each evidence draw the whole set."
  [m t]
  (into [(init-move m true)]
        (for [{:keys [outcome] {:keys [p a]} :with} (:states t) :when (and outcome p)]
          [outcome
           (case outcome
             (:insert-proposal :upon-proposal-in-propose) {:p p :v (first a)}
             (:upon-proposal-in-propose-and-prevote :upon-proposal-in-prevote-or-commit-and-prevote)
             {:p p :v (first a) :vr (second a)}
             :upon-quorum-of-prevotes-any {:p p :evidence #(t/prevotes-now % p)}
             :upon-quorum-of-precommits-any {:p p :evidence #(t/precommits-now % p)}
             :upon-proposal-in-precommit-no-decision {:p p :v (a 0) :r (a 1) :vr (a 2)}
             (:on-timeout-propose :on-quorum-of-nil-prevotes) {:p p}
             :on-round-catchup (let [r (first a)]
                                 {:p p :r r :ev-propose #(get-in % [:msgs-propose r])
                                  :ev-prevote #(get-in % [:msgs-prevote r]) :ev-precommit #(get-in % [:msgs-precommit r])}))])))

(defn- fork
  "Spec s's Agreement at instance m: violated, with an EDN trace whose moves the .qnt takes,
  ending in a fork.  The .qnt's end state."
  [s m]
  (let [r (check s)
        i (inv r 'agreement)
        tr (:trace i)
        {:keys [states error]} (qnt-run (qnt-moves m tr))
        end (last states)]
    (is (= :violated (:verdict i)))
    (is (= tr (edn/read-string (pr-str tr))) "the trace is EDN")
    (is (not (t/agreement? m (:value (last (:states tr))))))
    (is (= complete-run (re-find #"none came" (str error))) "the .qnt takes every move")
    (is (= (dissoc (t/project end) :instance) (:value (last (:states tr)))) "to the state the search found")
    (is (not (t/agreement? m end)))
    end))

(deftest n4-f2-agreement-violated
  (testing "the faulty proposer of round 3 proposes v0 to p1 and v1 to p2; p3 and p4 prevote
            and precommit both, and each correct process decides its own"
    (let [end (fork 'writ.spec-demo.quint-tendermint-n4-f2-spec t/n4-f2)]
      (is (= {"p1" "v0" "p2" "v1"} (:decision end)))
      (testing "the fork is accountable: both faulty processes equivocate"
        (is (t/accountability? t/n4-f2 end))
        (is (every? #(t/equivocation-by? end %) ["p3" "p4"]))))))

(deftest n5-f2-agreement-violated
  (let [end (fork 'writ.spec-demo.quint-tendermint-n5-f2-spec t/n5-f2)]
    (is (= #{"v0" "v1"} (set (vals (dissoc (:decision end) "p3")))))
    (is (t/accountability? t/n5-f2 end))))

(defn- amnesic-fork
  "At n5_f2 (m, or its TLA+ variant): p1 locks and precommits v0 in round 0 and p2 v1 in
  round 1, each on the faulty processes' prevotes; all three time out in round 3, where p3
  sees the nil quorum; then p1 decides v0 and p2 v1.  The catch-ups draw only round r's
  precommits as evidence, which the .qnt's OnRoundCatchup does not keep."
  [m]
  (let [cu (fn [p r] [:on-round-catchup {:p p :r r :ev-propose #{} :ev-prevote #{}
                                         :ev-precommit #(get-in % [:msgs-precommit r])}])]
    [(init-move m true)
     [:insert-proposal {:p "p1" :v "v0"}] [:upon-proposal-in-propose {:p "p1" :v "v0"}]
     [:upon-proposal-in-prevote-or-commit-and-prevote {:p "p1" :v "v0" :vr -1}]
     (cu "p2" 1) [:insert-proposal {:p "p2" :v "v1"}] [:upon-proposal-in-propose {:p "p2" :v "v1"}]
     [:upon-proposal-in-prevote-or-commit-and-prevote {:p "p2" :v "v1" :vr -1}]
     (cu "p1" 3) [:on-timeout-propose {:p "p1"}] (cu "p2" 3) [:on-timeout-propose {:p "p2"}]
     (cu "p3" 3) [:on-timeout-propose {:p "p3"}]
     [:on-quorum-of-nil-prevotes {:p "p3"}]
     [:upon-proposal-in-precommit-no-decision {:p "p1" :v "v0" :r 0 :vr -1}]
     [:upon-proposal-in-precommit-no-decision {:p "p2" :v "v1" :r 1 :vr -1}]]))

(deftest n5-f2-accountability-violated
  (let [{:keys [states error trace]} (qnt-run (amnesic-fork t/n5-f2))
        end (last states)]
    (testing "the .qnt takes the run, an EDN trace, and it ends in a fork no evidence accounts for"
      (is (= 17 (count states)) error)
      (is (= trace (edn/read-string (pr-str trace))))
      (is (= {"p1" "v0" "p2" "v1" "p3" "None"} (:decision end)))
      (is (not (t/agreement? t/n5-f2 end)))
      (is (not (t/accountability? t/n5-f2 end)))
      (is (not-any? #(or (t/equivocation-by? end %) (t/amnesia-by? t/n5-f2 end %)) ["p4" "p5"])))
    (testing "the nil quorum's evidencePrevote' forgot the faulty prevotes for v1 in round 1"
      (let [before (states 13) after (states 14)]
        (is (contains? (:evidence-prevote before) {:src "p4" :round 1 :id "v1"}))
        (is (not (contains? (:evidence-prevote after) {:src "p4" :round 1 :id "v1"})))))
    (testing "with the TLA+ original's evidence updates the same run is accountable: both
              faulty processes show amnesia"
      (let [end (last (:states (qnt-run (amnesic-fork t/n5-f2-tla))))]
        (is (not (t/agreement? t/n5-f2 end)))
        (is (t/accountability? t/n5-f2 end))
        (is (every? #(t/amnesia-by? t/n5-f2 end %) ["p4" "p5"]))))))

;; --- the census: the search's cuts ------------------------------------------------------------

(defn- layers
  "The states reduced-next-states reaches from s0 within each number of steps up to d."
  [m s0 d]
  (reductions (fn [seen _] (into seen (mapcat #(t/reduced-next-states m %) seen))) #{s0} (range d)))

(defn- correct-part
  "s projected, its messages those of the correct processes: what a smaller Init's run keeps
  step for step."
  [m s]
  (reduce (fn [s k] (update s k (fn [by] (into {} (for [[r ms] by] [r (corr-only m ms)])))))
          (t/project s) [:msgs-propose :msgs-prevote :msgs-precommit]))

(defn- random-subset [^java.util.Random rng p xs] (set (filter (fn [_] (< (.nextDouble rng) p)) (sort-by pr-str xs))))

(defn- random-init [^java.util.Random rng m p]
  (t/init-state m (random-subset rng p (t/faulty-proposals m)) (random-subset rng p (t/faulty-pres m))
                (random-subset rng p (t/faulty-pres m))))

(deftest the-full-init-covers-every-init
  (testing "from Init drawing some faulty messages, every state within 6 steps has one with
            the same correct processes' vars and messages within 6 steps of the full draw"
    (let [m t/n4-f1
          full (map #(set (map (partial correct-part m) %)) (layers m (t/project (t/full-init m)) 6))
          rng (java.util.Random. 3)]
      (doseq [p [0.1 0.3 0.6]
              _ (range 3)
              :let [init (t/project (random-init rng m p))]]
        (doseq [[small big] (map vector (layers m init 6) full)]
          (is (empty? (remove big (map (partial correct-part m) small)))))))))

(defn- walk
  "States of a random run of the .qnt's every draw from s, up to n steps."
  [^java.util.Random rng m s n]
  (loop [s s acc [s] i 0]
    (let [nx (vec (sort-by pr-str (t/next-states m s)))]
      (if (or (= i n) (empty? nx))
        acc
        (let [s' (nth nx (.nextInt rng (count nx)))] (recur s' (conj acc s') (inc i)))))))

(def ^:private walked
  (delay (let [rng (java.util.Random. 5)]
           (vec (distinct (for [_ (range 12) s (walk rng t/n4-f1 (random-init rng t/n4-f1 0.08) 14)] s))))))

(deftest the-projection-is-exact
  (let [m t/n4-f1]
    (testing "from states of random runs of every draw, Next's states projected are the
              projected state's Next with each evidence draw the whole set"
      (is (< 100 (count @walked)))
      (doseq [s @walked]
        (is (= (set (map t/project (t/next-states m s))) (t/reduced-next-states m (t/project s))))))
    (testing "and the spec's events give those states"
      (doseq [s (map t/project @walked)]
        (is (= (t/reduced-next-states m s)
               (set (for [p (:corr m) a (keys t/next-actions) d (t/enabled-draws m a s p)]
                      (t/take-action m a s p d)))))))
    (testing "Accountability is Agreement at n4_f1, whatever the evidence: with 1 faulty
              process no 2 are detected, so a fork is never accounted for"
      (doseq [s @walked
              :let [forked (assoc s :decision {"p1" "v0" "p2" "v1" "p3" "None"})]]
        (is (= (t/agreement? m s) (t/accountability? m s)))
        (is (not (t/accountability? m forked)))))))

(defn- check-kernel-theorem!
  "Verify theorem `thm` is kernel-checked with exact statement `expected` and standard axioms only."
  [thm expected]
  (let [stmt (rch/statement thm)
        ax (a/collect-axioms thm)]
    (is (some? stmt) (str thm " missing"))
    (when stmt
      (is (ktc/def-eq? (ktc/mk-tc (a/env)) stmt (core-support/term expected))
          (str thm " statement mismatch")))
    (is (some? ax) (str thm " axioms must be non-nil"))
    (is (every? rch/allowed-axioms ax) (str thm " unexpected axioms: " (pr-str ax)))
    ax))

(deftest n4-f1-agreement-unbounded-and-n4-f2-accountability
  (core-support/isolated-session
   (fn []
     (is (= :ok (kp/check-all!)))
     (testing "unbounded-round (r : Nat) n4_f1 Agreement and Validity hold for both TLA+ and .qnt"
       (check-kernel-theorem!
        "TM.n4f1_agreement"
        '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1)
                             (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1 s))))
       (check-kernel-theorem!
        "TM.n4f1_qnt_agreement"
        '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug)
                             (fn [_ :- Unit, s :- TM.State] (TM.Agreement TM.n4f1QntBug s))))
       (check-kernel-theorem!
        "TM.n4f1_validity"
        '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1)
                             (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1 s))))
       (check-kernel-theorem!
        "TM.n4f1_qnt_validity"
        '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f1QntBug)
                             (fn [_ :- Unit, s :- TM.State] (TM.Validity TM.n4f1QntBug s)))))
     (testing "unbounded-round n4_f2 Accountability holds for both TLA+ and .qnt (no nil quorum can form at n4_f2)"
       (is (empty? (check-kernel-theorem!
                    "TM.n4f2_no_nil_quorum"
                    '(forall [inst :- TM.Inst, hcorr :- (= (=> TM.Proc Prop) (TM.Inst.corr inst) TM.n4f2Corr)]
                             (Writ.RTS.Invariant Unit TM.State Unit (TM.rts inst)
                                                 (fn [_ :- Unit, s :- TM.State] (TM.NoNilQuorum s)))))))
       (check-kernel-theorem!
        "TM.n4f2_accountability"
        '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2Tla)
                             (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s))))
       (check-kernel-theorem!
        "TM.n4f2_qnt_accountability"
        '(Writ.RTS.Invariant Unit TM.State Unit (TM.rts TM.n4f2QntBug)
                             (fn [_ :- Unit, s :- TM.State] (TM.AccountabilityN4F2 s))))))))
