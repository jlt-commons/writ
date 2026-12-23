(ns writ.quint-lightclient-test
  "quint's examples/cosmos/lightclient (Apache-2.0, Copyright 2022 Informal Systems) at
  Lightclient_4_3_correct, which quint's CI verifies with --init=Init --step=Next: the
  verdicts of its 19 invariant candidates.  Apalache's, recorded with the TLA+ original
  (cometbft spec/light-client/verification, MC4_3_correct): TargetHeightOnSuccessInv,
  StoredHeadersAreVerifiedOrNotTrustedInv, CorrectnessInv, NoTrustOnFaultyBlockInv,
  ProofOfChainOfTrustInv, NoFailedBlocksOnSuccessInv, Complexity and ApiPostInv hold;
  StoredHeadersAreVerifiedInv, PositiveBeforeTrustedHeaderExpires,
  CorrectPrimaryAndTimeliness, PrecisionInv, PrecisionBuggyInv and
  SuccessOnCorrectPrimaryAndChainOfTrustGlobal and Local are violated.  The .qnt's
  comments: NeverFinish, NeverFinishNegative and NeverFinishPositive are false;
  NeverFinishNegativeWhenTrusted, which they say holds, is violated at this instance's
  clock drift.  Then the census behind the finite draws (quint-lightclient's notes)."
  (:require [clojure.edn :as edn]
            [clojure.set :as set]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.quint-lightclient :as lc]))

(defn- check [s] (spec/check s {:seed 1 :adequacy false :cache false :more-trials false}))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- failed-laws [r] (set (map second (re-seq #"(?m)^law `([^`]+)` fails" (:message r)))))

(def ^:private chains
  (for [t2 lc/block-2-times v lc/validators] (lc/blockchain t2 v)))

;; --- the states, outside writ --------------------------------------------------------------

(defn- initial-states
  "Init's states over blockchain bc, Faulty {}, the clocks drawn as the spec draws them."
  [bc]
  (for [c (lc/clocks bc (:time (bc lc/ultimate-height)))]
    (lc/lc-init {:blockchain bc :faulty #{} :ref-clock (:r c)} (:l c))))

(defn- successors
  "Next's states from s, its draws as the spec's `on system` draws them."
  [s]
  (let [cs (lc/clocks (:blockchain s) (:ref-clock s))]
    (set (concat (keep identity (for [nh lc/lc-heights c cs] (lc/next-state s nh c)))
                 (keep #(lc/done-state s %) cs)))))

(defn- reachable
  "Every state reachable from states inits."
  [inits]
  (loop [seen (set inits) front (vec (set inits))]
    (if (empty? front)
      seen
      (let [nx (vec (remove seen (distinct (mapcat successors front))))]
        (recur (into seen nx) nx)))))

(def ^:private rep-states
  (delay (reachable (mapcat initial-states chains))))

;; --- the invariants that hold --------------------------------------------------------------

(deftest holds
  (let [r (check 'writ.spec-demo.quint-lightclient-spec)
        mc (:model-check r)
        ended (remove lc/never-finish? @rep-states)]
    (testing "every state is searched: the 4399 Init and Next reach, the state before Init
              and the 28 chains drawn"
      (is (= 4399 (count @rep-states)))
      (is (= 4429 (:states mc)))
      (is (= :explored-all-reachable-states (get-in mc [:termination :kind]))))
    (testing "the eight hold in every state, proved by the model check"
      (doseq [nm '[target-height-on-success correctness no-trust-on-faulty-block
                   stored-headers-are-verified-or-not-trusted proof-of-chain-of-trust
                   no-failed-blocks-on-success complexity api-post]]
        (is (= :proved (:verdict (inv r nm))) (str nm))))
    (testing "the client ends deadlocked, as the .qnt says (termination is a deadlock), in
              every state it has finished, and VerifyToTargetDone is never enabled: a step to
              block 3 that succeeds finishes it"
      (is (= #{"quint-lightclient#deadlock" "quint-lightclient:system:done"} (failed-laws r)) (:message r))
      (is (= (count ended) (count (:deadlocks mc))))
      (is (every? #(not= "working" (get-in (last (:states %)) [:value :state])) (:deadlocks mc)))
      (is (not-any? #(lc/verify-done %) (filter lc/never-finish? @rep-states))))))

;; --- the invariants that are violated ------------------------------------------------------

(defn- violation
  "Invariant nm of spec s's model check: violated, with an EDN trace ending in a state that
  breaks property p."
  [r nm p]
  (let [i (inv r nm) t (:trace i) end (:value (last (:states t)))]
    (is (= :violated (:verdict i)) (str nm))
    (is (= t (edn/read-string (pr-str t))) "the trace is EDN")
    (is (not (p end)) (str nm " breaks at the trace's end"))
    end))

(deftest violated-on-failure
  (let [r (check 'writ.spec-demo.quint-lightclient-failure-spec)
        ends (for [[nm p] [['never-finish lc/never-finish?]
                           ['never-finish-negative lc/never-finish-negative?]
                           ['never-finish-negative-when-trusted lc/never-finish-negative-when-trusted?]
                           ['correct-primary-and-timeliness lc/correct-primary-and-timeliness?]
                           ['success-on-correct-primary-and-chain-of-trust-local lc/success-on-correct-primary-and-chain-of-trust-local?]
                           ['success-on-correct-primary-and-chain-of-trust-global lc/success-on-correct-primary-and-chain-of-trust-global?]
                           ['precision lc/precision-inv?]
                           ['precision-buggy lc/precision-buggy-inv?]]]
               (violation r nm p))
        end (first ends)
        b1 ((:blockchain end) 1)]
    (testing "one run breaks all eight: block 1 is not trusted at the local clock the client
              fetched block 3 at, so it fails, while refClock still trusts block 1, and no
              block lied, not even in its commits"
      (is (apply = ends))
      (is (= "finishedFailure" (:state end)))
      (is (not (lc/in-trusting-period-local? (:prev-local-clock end) b1)))
      (is (lc/in-trusting-period? (:ref-clock end) b1))
      (is (every? (fn [[h b]] (and (= (:header b) ((:blockchain end) h)) (= (:commits b) (get-in b [:header :vs]))))
                  (:fetched end))))))

(deftest violated-on-success
  (testing "NeverFinishPositive: the client verifies block 3 from block 1 in one step"
    (let [end (violation (check 'writ.spec-demo.quint-lightclient-positive-spec) 'never-finish-positive lc/never-finish-positive?)]
      (is (= "finishedSuccess" (:state end)))
      (is (= 1 (:nprobes end)))))
  (testing "StoredHeadersAreVerifiedInv: then the local clock passes block 1's period"
    (let [end (violation (check 'writ.spec-demo.quint-lightclient-success-spec) 'stored-headers-are-verified
                         lc/stored-headers-are-verified-inv?)]
      (is (= "finishedSuccess" (:state end)))
      (is (not (lc/in-trusting-period-local? (:local-clock end) ((:blockchain end) 1))))))
  (testing "PositiveBeforeTrustedHeaderExpires: then refClock passes it"
    (let [end (violation (check 'writ.spec-demo.quint-lightclient-expired-spec) 'positive-before-trusted-header-expires
                         lc/positive-before-trusted-header-expires?)]
      (is (not (lc/in-trusting-period? (:ref-clock end) ((:blockchain end) 1)))))))

(deftest false-law-refused
  (testing "ApiPostInv's Surely conjunct with the period taken off once is violated: the local
            clock goes back below it after the client fails"
    (let [r (check 'writ.spec-demo.quint-lightclient-drift-spec)
          i (inv r 'api-post-once)
          t (:trace i)
          end (:value (last (:states t)))]
      (is (= :violated (:verdict i)))
      (is (= "finishedFailure" (:state end)))
      (is (lc/in-trusting-period-local? (:local-clock end) ((:blockchain end) 1)))
      (is (not (lc/in-trusting-period-local-surely? (:local-clock end) ((:blockchain end) 1)))
          "and ApiPostInv's own conjunct is not broken there"))))

;; --- the census: the finite draws reach what quint's reach ---------------------------------

(defn- subsets [xs] (reduce (fn [ss x] (into ss (map #(conj % x) ss))) [#{}] xs))

(def ^:private nonempty (remove empty? (subsets (sort lc/all-nodes))))

(defn- commits-of [vs] (filter #(and (set/subset? % vs) (lc/two-thirds? vs %)) (subsets (sort vs))))

(defn- fields [bc k] (into {} (for [[h hd] bc] [h (k hd)])))

(deftest chain-bits
  (testing "InitToHeight's chains give 7 bit triples, one chain of `validators` each"
    (let [allowed (set (for [vs2 nonempty lc3 (commits-of vs2) vs3 nonempty lc4 (commits-of vs3)]
                         (lc/chain-bits (lc/chain {1 lc/all-nodes 2 vs2 3 vs3 4 lc/all-nodes}
                                                  {1 #{} 2 lc/all-nodes 3 lc3 4 lc4} {1 1 2 2 3 3 4 4}))))]
      (is (= 7 (count allowed)))
      (is (= allowed (set (map #(lc/chain-bits (lc/blockchain 2 %)) lc/validators))))))
  (testing "each chain drawn is one InitToHeight allows, Faulty {} and refClock its last block's time"
    (doseq [bc chains]
      (is (lc/chain-allowed? #{} (fields bc :vs) (fields bc :last-commit) (fields bc :time) (:time (bc 4))))))
  (testing "and a false one is refused: block 2's commit short of two thirds"
    (let [bc (lc/blockchain 5 (first lc/validators))]
      (is (not (lc/chain-allowed? #{} (fields bc :vs) (assoc (fields bc :last-commit) 2 #{"n1" "n2"})
                                  (fields bc :time) 7))))))

(deftest clocks-cover
  (testing "every clock pair AdvanceClocks may draw has one of `clocks` with its atoms and no
            larger refClock"
    (let [rng (java.util.Random. 7)
          states (take 300 (shuffle (vec @rep-states)))]
      (doseq [s states
              :let [bc (:blockchain s) r0 (:ref-clock s) cs (lc/clocks bc r0)]
              _ (range 20)
              :let [r (+ r0 (.nextInt rng 1500)) l (+ r (- (.nextInt rng 7) 3))]]
        (is (some #(and (<= (:r %) r) (= (lc/clock-atoms bc (:r %) (:l %)) (lc/clock-atoms bc r l))) cs)
            (pr-str [r0 r l]))))))

(defn- abstractions [t2s]
  (set (for [t2 t2s v lc/validators s (reachable (initial-states (lc/blockchain t2 v)))]
         (lc/abstraction s))))

(def ^:private classes
  "Block 2's times by the order of its clock thresholds among block 1's: 2..14 overlap them,
  15 to 1375 lie past them all (15 stands for each), past 1375 the first refClock reaches
  block 1's."
  (concat (range 2 16) (range 1376 1401)))

(deftest census
  (let [reps (abstractions lc/block-2-times)]
    (testing "the four times of block 2 reach every abstract state each of the 39 classes does"
      (is (= 497 (count reps)))
      (is (= reps (abstractions classes))))
    (when (System/getenv "WRIT_SLOW")
      (testing "and every time from 2 to 1400 (about 5 minutes)"
        (is (= reps (abstractions (range 2 1401))))))))

(def ^:private props
  [lc/never-finish? lc/never-finish-negative? lc/never-finish-negative-when-trusted? lc/never-finish-positive?
   lc/target-height-on-success-inv? lc/correctness-inv? lc/no-trust-on-faulty-block-inv?
   lc/stored-headers-are-verified-inv? lc/stored-headers-are-verified-or-not-trusted-inv?
   lc/proof-of-chain-of-trust-inv? lc/no-failed-blocks-on-success-inv? lc/positive-before-trusted-header-expires?
   lc/correct-primary-and-timeliness? lc/success-on-correct-primary-and-chain-of-trust-local?
   lc/success-on-correct-primary-and-chain-of-trust-global? lc/precision-inv? lc/precision-buggy-inv?
   lc/complexity? lc/api-post-inv?])

(defn- unmasked
  "s's abstraction without block 3's clock atoms, which the steps and properties read only
  behind block 1's or 2's."
  [s]
  (update (lc/abstraction s) :clocks #(subvec % 0 2)))

(defn- random-chain
  "A chain InitToHeight allows, any times, validators and commits, with its Faulty."
  [^java.util.Random rng]
  (let [pick #(nth % (.nextInt rng (count %)))
        vs {1 lc/all-nodes 2 (pick nonempty) 3 (pick nonempty) 4 (pick nonempty)}
        lc {1 #{} 2 (pick (commits-of (vs 1))) 3 (pick (commits-of (vs 2))) 4 (pick (commits-of (vs 3)))}
        t2 (+ 2 (.nextInt rng 1399)) t3 (+ t2 1 (.nextInt rng 1399)) t4 (+ t3 1 (.nextInt rng 1399))
        ts {1 1 2 t2 3 t3 4 t4}
        faulty (pick (filter #(lc/chain-allowed? % vs lc ts t4) (subsets (sort lc/all-nodes))))]
    [(lc/chain vs lc ts) faulty]))

(deftest abstraction-reads-what-the-properties-read
  (let [rng (java.util.Random. 11)
        sampled (for [_ (range 40)
                      :let [[bc faulty] (random-chain rng)]
                      s (reachable (map #(assoc % :faulty faulty) (initial-states bc)))]
                  s)
        states (concat @rep-states sampled)
        reps (set (map unmasked @rep-states))]
    (testing "chains of any times, validators and Faulty reach no abstract state the four do not"
      (is (empty? (remove reps (map unmasked sampled)))))
    (testing "states alike in it give each property one value"
      (doseq [[a ss] (group-by unmasked states)]
        (is (apply = (map (fn [s] (mapv #(% s) props)) ss)) (pr-str a))))))
