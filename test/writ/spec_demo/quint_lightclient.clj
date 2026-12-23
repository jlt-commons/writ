(ns writ.spec-demo.quint-lightclient
  "quint's examples/cosmos/lightclient (Apache-2.0, Copyright 2022 Informal Systems):
  Lightclient.qnt, Blockchain.qnt, LCVerificationApi.qnt and typedefs.qnt, the Tendermint
  light client's bisection, at the instance Lightclient_4_3_correct.

  A header is {:height :time :last-commit :vs :next-vs}, a light block {:header :commits},
  the blockchain {height header}.  The state holds quint's vars by name: the light
  client's (:state :next-height :nprobes :fetched :status :latest :prev-verified
  :prev-current :prev-local-clock :prev-verdict), the API's :local-clock and the
  blockchain's (:ref-clock :blockchain :faulty)."
  (:require [clojure.set :as set]))

;; --- module Lightclient_4_3_correct ------------------------------------------------------

(def all-nodes #{"n1" "n2" "n3" "n4"})
(def trusted-height 1)
(def target-height 3)
(def trusting-period 1400)
(def clock-drift 10)
(def real-clock-drift 3)
(def primary-correct? true)
(def faulty-ratio [1 3])

(def ultimate-height (inc target-height))

;; --- module Blockchain -------------------------------------------------------------------

(def heights (set (range 1 (inc ultimate-height))))

(defn in-trusting-period?
  "InTrustingPeriod, at refClock r."
  [r header]
  (< r (+ (:time header) trusting-period)))

(defn two-thirds?
  "TwoThirds: pNodes has more than 2/3 of pVS's power."
  [p-vs p-nodes]
  (> (* 3 (count (set/intersection p-vs p-nodes))) (* 2 (count p-vs))))

(defn faulty-validators-fewer-than?
  "FaultyValidatorsFewerThan."
  [p-faulty p-vs [a b]]
  (let [fp (count (set/intersection p-faulty p-vs))
        cp (count (set/difference p-vs p-faulty))]
    (< (* fp b) (* (+ cp fp) a))))

(defn light-block-allowed-by-signatures?
  "IsLightBlockAllowedByDigitalSignatures: what a faulty primary may send."
  [s ht block]
  (or (= (:header block) (get (:blockchain s) ht))
      (and (set/subset? (:commits block) (:faulty s))
           (= ht (get-in block [:header :height]))
           (>= (get-in block [:header :time]) 0))))

(defn chain
  "InitToHeight's blockchain from its draws vs, last-commit and timestamp, {height _}."
  [vs last-commit timestamp]
  (into {} (for [h heights]
             [h {:height h :time (timestamp h) :vs (vs h)
                 :next-vs (if (< h ultimate-height) (vs (inc h)) all-nodes)
                 :last-commit (last-commit h)}])))

(defn chain-allowed?
  "InitToHeight's constraints on its draws, faulty initFaulty and r refClockInit."
  [faulty vs last-commit timestamp r]
  (and (>= r (timestamp ultimate-height))
       (= 1 (timestamp 1))
       (= all-nodes (vs 1))
       (= #{} (last-commit 1))
       (every? (fn [h] (and (set/subset? (last-commit h) (vs (dec h)))
                            (two-thirds? (vs (dec h)) (last-commit h))
                            (faulty-validators-fewer-than? faulty (vs h) faulty-ratio)
                            (> (timestamp h) (timestamp (dec h)))
                            (< (timestamp h) (+ (timestamp (dec h)) trusting-period))))
               (disj heights 1))))

;; --- module LCVerificationApi ------------------------------------------------------------

(defn in-trusting-period-local?
  "InTrustingPeriodLocal, at localClock l."
  [l header]
  (< l (- (+ (:time header) trusting-period) clock-drift)))

(defn in-trusting-period-local-surely?
  "InTrustingPeriodLocalSurely."
  [l header]
  (< l (- (+ (:time header) trusting-period) (* 2 clock-drift))))

(defn local-clock-within-drift?
  "IsLocalClockWithinDrift."
  [local global]
  (and (<= (- global real-clock-drift) local) (<= local (+ global real-clock-drift))))

(defn signed-by-one-third-of-trusted?
  "SignedByOneThirdOfTrusted."
  [trusted untrusted]
  (let [tp (count (get-in trusted [:header :next-vs]))
        sp (count (set/intersection (:commits untrusted) (get-in trusted [:header :next-vs])))]
    (> (* 3 sp) tp)))

(defn valid-and-verified-pre-untimed?
  "ValidAndVerifiedPreUntimed."
  [trusted untrusted]
  (let [thdr (:header trusted) uhdr (:header untrusted)]
    (and (< (:height thdr) (:height uhdr))
         (< (:time thdr) (:time uhdr))
         (set/subset? (:commits untrusted) (:vs uhdr))
         (> (* 3 (count (:commits untrusted))) (* 2 (count (:vs uhdr))))
         (or (not= (inc (:height thdr)) (:height uhdr)) (= (:next-vs thdr) (:vs uhdr))))))

(defn valid-and-verified-pre?
  "ValidAndVerifiedPre, at localClock l."
  [l trusted untrusted check-future?]
  (and (in-trusting-period-local? l (:header trusted))
       (or (not check-future?) (< (get-in untrusted [:header :time]) (+ l clock-drift)))
       (valid-and-verified-pre-untimed? trusted untrusted)))

(defn- adjacent-or-signed? [trusted untrusted]
  (or (= (get-in untrusted [:header :height]) (inc (get-in trusted [:header :height])))
      (signed-by-one-third-of-trusted? trusted untrusted)))

(defn valid-and-verified-untimed
  "ValidAndVerifiedUntimed."
  [trusted untrusted]
  (cond (not (valid-and-verified-pre-untimed? trusted untrusted)) "INVALID"
        (adjacent-or-signed? trusted untrusted) "SUCCESS"
        :else "NOT_ENOUGH_TRUST"))

(defn valid-and-verified
  "ValidAndVerified, at localClock l."
  [l trusted untrusted check-future?]
  (cond (not (valid-and-verified-pre? l trusted untrusted check-future?)) "INVALID"
        (not (in-trusting-period-local? l (:header untrusted))) "FAILED_TRUSTING_PERIOD"
        (adjacent-or-signed? trusted untrusted) "SUCCESS"
        :else "NOT_ENOUGH_TRUST"))

(defn- pairs [dom] (for [lh dom rh dom] [lh rh]))

(defn light-store-inv?
  "LightStoreInv."
  [fetched status]
  (let [dom (set (keys fetched))]
    (every? (fn [[lh rh]]
              (or (>= lh rh)
                  (not= "StateVerified" (status lh))
                  (not= "StateVerified" (status rh))
                  (some (fn [mh] (and (< lh mh) (< mh rh) (= "StateVerified" (status mh)))) dom)
                  (= "SUCCESS" (valid-and-verified-untimed (fetched lh) (fetched rh)))))
            (pairs dom))))

(defn api-correctness-inv?
  "LCVerificationApi's CorrectnessInv."
  [blockchain fetched status]
  (every? (fn [h] (or (not= "StateVerified" (status h))
                      (= (:header (fetched h)) (blockchain h))))
          (keys fetched)))

(defn api-no-failed-blocks-inv?
  "LCVerificationApi's NoFailedBlocksOnSuccessInv."
  [fetched status]
  (every? #(not= "StateFailed" (status %)) (keys fetched)))

(defn verify-to-target-post?
  "VerifyToTargetPost, at localClock l."
  [l blockchain peer-correct? fetched status trusted-h target-h final-state]
  (let [trusted-header (:header (fetched trusted-h))]
    (and (= "StateVerified" (status trusted-h))
         (contains? fetched trusted-h)
         (= trusted-header (blockchain trusted-h))
         (or (not peer-correct?) (api-correctness-inv? blockchain fetched status))
         (or (not (and peer-correct? (in-trusting-period-local-surely? l trusted-header)))
             (= "finishedSuccess" final-state))
         (or (not= "finishedSuccess" final-state)
             (and (= "StateVerified" (status target-h))
                  (contains? fetched target-h)
                  (api-no-failed-blocks-inv? fetched status)))
         (light-store-inv? fetched status))))

;; --- module Lightclient ------------------------------------------------------------------

(def lc-heights (set (range trusted-height (inc target-height))))

(defn monitor
  "MonitorTransition."
  [s verified current local-clock verdict]
  (assoc s :prev-verified verified :prev-current current
         :prev-local-clock local-clock :prev-verdict verdict))

(defn lc-init
  "LCInit, from the blockchain's initial state b and the local clock tm drawn."
  [b tm]
  (let [trusted {:header (get (:blockchain b) trusted-height) :commits all-nodes}]
    (-> b
        (assoc :local-clock tm :state "working" :next-height target-height :nprobes 0
               :fetched {trusted-height trusted} :status {trusted-height "StateVerified"}
               :latest trusted)
        ;; the .qnt reads API::localClock unprimed in Init; TLA+'s LCInit, which it ports,
        ;; has localClock = tm there, so prevLocalClock is tm
        (monitor trusted trusted tm "SUCCESS"))))

(defn copy-light-block-from-chain
  "The one block CopyLightBlockFromChain allows at height."
  [s height]
  (let [bc (:blockchain s)]
    {:header (bc height)
     :commits (if (< height ultimate-height)
                (:last-commit (bc (inc height)))
                (:vs (bc height)))}))

(defn can-schedule-to?
  "CanScheduleTo."
  [new-height p-latest p-next p-target]
  (let [ht (get-in p-latest [:header :height])]
    (or (and (= ht p-next) (< p-next new-height) (<= new-height p-target))
        (and (< ht p-next) (< ht p-target) (< ht new-height) (< new-height p-next))
        (and (= ht p-target) (= new-height p-target)))))

(defn fetch-current
  "VerifyToTargetLoop's current, when nextHeight is not in the light store.  The primary
  is correct, so FetchLightBlockInto allows one block of LightBlocks, the chain's copy."
  [s]
  (copy-light-block-from-chain s (:next-height s)))

(defn verify-loop
  "VerifyToTargetLoop's light client update, newHeight drawn, or nil when it is disabled.
  It reads the clocks before AdvanceClocks moves them."
  [s new-height]
  (when (< (get-in s [:latest :header :height]) target-height)
    (let [nh (:next-height s)
          stored? (contains? (:fetched s) nh)
          current (if stored? ((:fetched s) nh) (fetch-current s))
          s1 (cond-> (update s :nprobes inc)
               (not stored?) (assoc :fetched (assoc (:fetched s) (get-in current [:header :height]) current)))
          verdict (valid-and-verified (:local-clock s) (:latest s) current true)
          s2 (monitor s1 (:latest s) current (:local-clock s) verdict)]
      (case verdict
        "SUCCESS"
        (when (can-schedule-to? new-height current nh target-height)
          (assoc s2 :status (assoc (:status s) nh "StateVerified") :latest current
                 :state (if (< (get-in current [:header :height]) target-height) "working" "finishedSuccess")
                 :next-height new-height))
        "NOT_ENOUGH_TRUST"
        (when (can-schedule-to? new-height (:latest s) nh target-height)
          (assoc s2 :status (assoc (:status s) nh "StateUnverified") :next-height new-height))
        (assoc s2 :status (assoc (:status s) nh "StateFailed") :state "finishedFailure")))))

(defn verify-done
  "VerifyToTargetDone, or nil when disabled."
  [s]
  (when (>= (get-in s [:latest :header :height]) target-height)
    (assoc s :state "finishedSuccess")))

(defn advance-clocks
  "AdvanceClocks to refClock r and localClock l, or nil when they are not allowed."
  [s {:keys [r l]}]
  (when (and (>= r (:ref-clock s)) (>= l 0) (local-clock-within-drift? l r))
    (assoc s :ref-clock r :local-clock l)))

;; --- the properties ----------------------------------------------------------------------

(defn- header-at [s h] (get (:blockchain s) h))

(defn never-finish? [s] (= "working" (:state s)))
(defn never-finish-negative? [s] (not= "finishedFailure" (:state s)))
(defn never-finish-negative-when-trusted? [s]
  (or (not (in-trusting-period? (:ref-clock s) (header-at s trusted-height)))
      (not= "finishedFailure" (:state s))))
(defn never-finish-positive? [s] (not= "finishedSuccess" (:state s)))

(defn target-height-on-success-inv? [s]
  (or (not= "finishedSuccess" (:state s))
      (and (contains? (:fetched s) target-height)
           (= "StateVerified" ((:status s) target-height)))))

(defn correctness-inv? [s]
  (api-correctness-inv? (:blockchain s) (:fetched s) (:status s)))

(defn no-trust-on-faulty-block-inv? [s]
  (or (not (and (= "finishedSuccess" (:state s))
                (= (:header ((:fetched s) target-height)) (header-at s target-height))))
      (correctness-inv? s)))

(defn- stored-pairs? [s ok?]
  (or (not= "finishedSuccess" (:state s))
      (let [dom (set (keys (:fetched s)))]
        (every? (fn [[lh rh]] (or (>= lh rh)
                                  (some (fn [mh] (and (< lh mh) (< mh rh))) dom)
                                  (ok? lh rh)))
                (pairs dom)))))

(defn- vv-success? [s lh rh]
  (= "SUCCESS" (valid-and-verified (:local-clock s) ((:fetched s) lh) ((:fetched s) rh) false)))

(defn stored-headers-are-verified-inv? [s]
  (stored-pairs? s (fn [lh rh] (vv-success? s lh rh))))

(defn stored-headers-are-verified-or-not-trusted-inv? [s]
  (stored-pairs? s (fn [lh rh] (or (vv-success? s lh rh)
                                   (not (in-trusting-period-local? (:local-clock s) (:header ((:fetched s) lh))))))))

(defn proof-of-chain-of-trust-inv? [s]
  (or (not= "finishedSuccess" (:state s))
      (let [dom (set (keys (:fetched s))) st (:status s)]
        (every? (fn [[lh rh]]
                  (or (>= lh rh)
                      (= "StateUnverified" (st lh))
                      (= "StateUnverified" (st rh))
                      (some (fn [mh] (and (< lh mh) (< mh rh) (= "StateVerified" (st mh)))) dom)
                      (not (in-trusting-period-local? (:local-clock s) (:header ((:fetched s) lh))))
                      (vv-success? s lh rh)))
                (pairs dom)))))

(defn no-failed-blocks-on-success-inv? [s]
  (or (not= "finishedSuccess" (:state s))
      (every? #(not= "StateFailed" ((:status s) %)) (keys (:fetched s)))))

(defn positive-before-trusted-header-expires? [s]
  (or (not= "finishedSuccess" (:state s))
      (in-trusting-period? (:ref-clock s) (header-at s trusted-height))))

(defn correct-primary-and-timeliness? [s]
  (or (not (and (in-trusting-period? (:ref-clock s) (header-at s trusted-height))
                (not= "working" (:state s))
                primary-correct?))
      (= "finishedSuccess" (:state s))))

(defn- success-on-chain-of-trust? [s trusted?]
  (or (not (and (some (fn [h] (and (= "StateVerified" ((:status s) h)) (trusted? (header-at s h))))
                      (keys (:fetched s)))
                (not= "working" (:state s))
                primary-correct?))
      (= "finishedSuccess" (:state s))))

(defn success-on-correct-primary-and-chain-of-trust-local? [s]
  (success-on-chain-of-trust? s #(in-trusting-period-local? (:local-clock s) %)))

(defn success-on-correct-primary-and-chain-of-trust-global? [s]
  (success-on-chain-of-trust? s #(in-trusting-period? (:ref-clock s) %)))

(defn- precision? [s lied?]
  (or (not= "finishedFailure" (:state s))
      (not (in-trusting-period? (:ref-clock s) (header-at s trusted-height)))
      (boolean (some #(lied? ((:fetched s) %) %) (keys (:fetched s))))))

(defn precision-inv? [s]
  (precision? s (fn [lb h] (or (not= (:header lb) (header-at s h))
                               (not= (:commits lb) (get-in lb [:header :vs]))))))

(defn precision-buggy-inv? [s]
  (precision? s (fn [lb h] (not= (:header lb) (header-at s h)))))

(defn complexity? [s]
  (let [n (inc (- target-height trusted-height))]
    (or (= "working" (:state s)) (<= (* 2 (:nprobes s)) (* n (dec n))))))

(defn api-post-inv? [s]
  (or (= "working" (:state s))
      (verify-to-target-post? (:local-clock s) (:blockchain s) primary-correct? (:fetched s) (:status s)
                              trusted-height target-height (:state s))))

;; --- the clocks the search draws ---------------------------------------------------------
;;
;; quint draws refClock and localClock from Int and Nat.  Every formula of the spec reads
;; them only through these comparisons with a header's time t (lc-heights' headers), at
;; refClock r and localClock l = r + d, |d| <= REAL_CLOCK_DRIFT:
;;   l < t + TRUSTING_PERIOD - CLOCK_DRIFT         InTrustingPeriodLocal
;;   l < t + TRUSTING_PERIOD - 2 * CLOCK_DRIFT     InTrustingPeriodLocalSurely
;;   t < l + CLOCK_DRIFT                           ValidAndVerifiedPre's future check
;;   r < t + TRUSTING_PERIOD                       InTrustingPeriod
;; Their truth values are `clock-atoms`.  For a fixed d, moving r down by one changes them
;; only from an r in `thresholds`.  So from any (r, d) allowed after a refClock r0, moving
;; down while keeping d stops at r0 or at a threshold, with the same atoms, r no larger,
;; and l >= r0 - 3 >= 0.  `clocks` is, for each atom vector, the least such r: every pair
;; quint may draw has one of them with the same atoms and no larger refClock, so every
;; later draw quint may make (refClock only grows) is open to it too.  The light client's
;; steps and every property read only the atoms, so the states the search reaches give the
;; properties the values quint's states give.  prevLocalClock, which nothing reads, keeps
;; the representative's localClock.

(def ^:private drifts (range (- real-clock-drift) (inc real-clock-drift)))

(defn clock-atoms
  "The truth of every clock comparison the spec makes, at refClock r and localClock l, of
  the headers of blockchain bc at the light client's heights."
  [bc r l]
  (vec (for [h (sort lc-heights) :let [hd (bc h)]]
         [(in-trusting-period-local? l hd) (in-trusting-period-local-surely? l hd)
          (< (:time hd) (+ l clock-drift)) (in-trusting-period? r hd)])))

(defn thresholds
  "The refClocks from which, at drift d, one step down changes clock-atoms."
  [bc]
  (set (for [h lc-heights :let [t (:time (bc h))] d drifts
             p [(- (+ t trusting-period) clock-drift d)
                (- (+ t trusting-period) (* 2 clock-drift) d)
                (+ (- t clock-drift d) 1)
                (+ t trusting-period)]]
         p)))

(defn clocks
  "The clocks AdvanceClocks draws after refClock r0 (InitToHeight's least, the last
  block's time, before Init): one {:r :l} per atom vector, the least r with it."
  [bc r0]
  (let [rs (sort (conj (set (filter #(>= % r0) (thresholds bc))) r0))]
    (set (vals (reduce (fn [m [r d]]
                         (let [l (+ r d) a (clock-atoms bc r l)]
                           (if (or (< l 0) (contains? m a)) m (assoc m a {:r r :l l}))))
                       {} (for [r rs d drifts] [r d]))))))

;; --- the blockchains the search draws ----------------------------------------------------
;;
;; The primary is correct, so the light client reads the chain only as copies of its
;; blocks (always equal to it), through the clock atoms above and through three bits:
;;   :skip  block 3's commits, block 4's lastCommit, sign a third of block 2's validators
;;          (SignedByOneThirdOfTrusted from block 1, the only non-adjacent pair)
;;   :p2    block 2's commits are its validators (PrecisionInv)
;;   :p3    block 3's commits are its validators
;; Every other test of ValidAndVerifiedPreUntimed holds of any chain InitToHeight makes.
;; Faulty is read only by a faulty primary, so it is {} (allowed: every block 2..4 has
;; validators).  Block 3's and 4's times are read by a step only in tests block 1's or 2's
;; settle first (t3 > t1, t2), so block 3 is at t2 + 1 and block 4 at t2 + 2, the least
;; they may be: refClock starts at block 4's time or later, so each refClock quint may
;; start from is open.  `validators` is one chain of each of the 7 bit triples InitToHeight
;; allows; quint-lightclient-test checks that they are all of them.

(defn chain-bits
  "The three bits of a blockchain bc the light client reads."
  [bc]
  {:skip (signed-by-one-third-of-trusted? {:header (bc 1)} {:commits (:last-commit (bc 4))})
   :p2 (= (:last-commit (bc 3)) (:vs (bc 2)))
   :p3 (= (:last-commit (bc 4)) (:vs (bc 3)))})

(def validators
  "[vs lastCommit] of blocks 2 and 3 (block 4's lastCommit), one of each allowed triple."
  (let [a all-nodes three #{"n1" "n2" "n3"}]
    [[{2 a 3 a} {3 a 4 a}]
     [{2 a 3 a} {3 a 4 three}]
     [{2 a 3 a} {3 three 4 a}]
     [{2 a 3 a} {3 three 4 three}]
     [{2 #{"n4"} 3 #{"n1"}} {3 #{"n4"} 4 #{"n1"}}]
     [{2 #{"n4"} 3 a} {3 #{"n4"} 4 three}]
     [{2 a 3 #{"n1"}} {3 three 4 #{"n1"}}]]))

(def block-2-times
  "The times of block 2 the search takes: their chains reach every abstract state
  (`abstraction`) block 2 at any time from 2 to 1400 reaches."
  [5 9 14 1380])

(defn blockchain
  "InitToHeight's blockchain with block 2 at time t2 and validators v of `validators`."
  [t2 [vs lc]]
  (chain (merge {1 all-nodes 4 all-nodes} vs) (merge {1 #{} 2 all-nodes} lc)
         {1 1 2 t2 3 (inc t2) 4 (+ t2 2)}))

;; --- Next --------------------------------------------------------------------------------

(defn next-state
  "Next, newHeight nh and the clocks c drawn: the light client is working, takes
  VerifyToTargetLoop or VerifyToTargetDone, and the clocks advance; nil when disabled."
  [s nh c]
  (when (= "working" (:state s))
    (some-> (verify-loop s nh) (advance-clocks c))))

(defn done-state
  "Next taking VerifyToTargetDone."
  [s c]
  (when (= "working" (:state s))
    (some-> (verify-done s) (advance-clocks c))))

;; --- what the properties read ------------------------------------------------------------

(defn- height-of [lb] (get-in lb [:header :height]))

(defn abstraction
  "What the light client and the properties read of state s: its light client vars, each
  light block by height with whether it is the chain's block and its commits its
  validators, the clock atoms and the chain's bits."
  [s]
  (let [bc (:blockchain s)]
    {:lc (-> (select-keys s [:state :next-height :nprobes :status :prev-verdict])
             (assoc :fetched (into {} (for [[h lb] (:fetched s)]
                                        [h [(= (:header lb) (bc h)) (= (:commits lb) (:vs (:header lb)))]]))
                    :latest (height-of (:latest s))
                    :prev-verified (height-of (:prev-verified s))
                    :prev-current (height-of (:prev-current s))))
     :clocks (clock-atoms bc (:ref-clock s) (:local-clock s))
     :bits (chain-bits bc)}))

(defn- init
  "Before Init has drawn: {}."
  [_]
  [:ready {}])
