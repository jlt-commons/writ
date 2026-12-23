(ns writ.quint-ics20-test
  "quint's examples/cosmos/ics20/ics20.qnt (Apache-2.0, Copyright 2023 Informal Systems),
  module ics20Test, with its verdicts: the four runs pass and BalanceNonNegative holds.

  The runs set balances and send amounts (2^63) step does not draw, so they are run as the
  code's fns in turn, each action's state the next one's."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.quint-ics20 :as i]
            [writ.spec-demo.quint-ics20-bad-spec]
            [writ.spec-demo.quint-ics20-mc-spec]
            [writ.spec-demo.quint-ics20-spec :as ts]))

(defn- check
  ([s] (check s {}))
  ([s o] (spec/check s (merge {:seed 1 :adequacy false :cache false :more-trials false} o))))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- moves [t] (vec (keep #(when (:env %) [(:outcome %) (:with %)]) (:states t))))

(def ^:private atom-d i/atom-denom)

(defn- hop [c] {:port "transfer" :channel c})

(defn- denom [& channels] {:base-denom "atom" :path (mapv hop channels)})

(defn- bal [s chain addr d] (ts/get-balance-in s chain addr d))

(defn- only [xs] (is (= 1 (count xs))) (first xs))

(deftest abcacba
  (testing "ABCACBATest: one ATOM goes A -> B -> C -> A -> C -> B -> A, every transfer
            acknowledged; alice is left 99 and darwin 1"
    (let [s0 i/initial
          _ (is (= 100 (bal s0 "A" "alice" atom-d)))
          s1 (ts/send-transfer s0 "A" "B" atom-d 1 "alice" "bob")
          s2 (ts/send-transfer s1 "B" "C" (denom "channelToA") 1 "bob" "charlie")
          s3 (ts/send-transfer s2 "C" "A" (denom "channelToB" "channelToA") 1 "charlie" "alice")
          s4 (ts/send-transfer s3 "A" "C" (denom "channelToC" "channelToB" "channelToA") 1 "alice" "bob")
          s5 (ts/send-transfer s4 "C" "B" (denom "channelToB" "channelToA") 1 "bob" "charlie")
          s6 (ts/send-transfer s5 "B" "A" (denom "channelToA") 1 "charlie" "darwin")]
      (is (every? some? [s1 s2 s3 s4 s5 s6]))
      (is (= 99 (bal s6 "A" "alice" atom-d)))
      (is (= 1 (bal s6 "A" "darwin" atom-d)))
      (testing "each step moved the coin"
        (is (= 1 (bal s1 "B" "bob" (denom "channelToA"))))
        (is (= 1 (bal s3 "A" "alice" (denom "channelToC" "channelToB" "channelToA"))))
        (is (= 1 (bal s5 "B" "charlie" (denom "channelToA"))))))))

(deftest transfer
  (testing "TransferTest, from ibc-go's transfer_test.go: 2^63 ATOM A -> B -> C, then C -> B"
    (let [amount 9223372036854775808
          a->b (denom "channelToA")
          b->c (denom "channelToB" "channelToA")
          s1 (ts/set-balance-in i/initial "A" "alice" atom-d amount)
          s2 (ts/send-transfer s1 "A" "B" atom-d amount "alice" "bob")
          _ (is (= amount (bal s2 "B" "bob" a->b)))
          s3 (ts/send-transfer s2 "B" "C" a->b amount "bob" "charlie")
          _ (is (= amount (bal s3 "C" "charlie" b->c)))
          _ (is (= 0 (bal s3 "B" "bob" a->b)))
          s4 (ts/send-transfer s3 "C" "B" b->c amount "charlie" "bob")]
      (is (every? some? [s2 s3 s4]))
      (is (= 0 (bal s4 "A" "alice" atom-d)))
      (is (= amount (bal s4 "B" "bob" a->b)))
      (is (= 0 (bal s4 "B" i/escrow-account a->b)))
      (is (= 0 (bal s4 "C" "charlie" b->c))))))

(deftest failed-ack
  (testing "FailedAckTest: A's escrow is cut to 49, so bob's 50 vouchers sent back fail to
            unescrow, the acknowledgement fails and B mints them back"
    (let [voucher (denom "channelToA")
          s0 i/initial
          _ (is (= [100 0 0] [(bal s0 "A" "alice" atom-d) (bal s0 "A" i/escrow-account atom-d) (bal s0 "B" "bob" atom-d)]))
          s1 (ts/send-transfer s0 "A" "B" atom-d 50 "alice" "bob")
          _ (is (= [50 50 50] [(bal s1 "A" "alice" atom-d) (bal s1 "A" i/escrow-account atom-d) (bal s1 "B" "bob" voucher)]))
          s2 (ts/set-balance-in s1 "A" i/escrow-account atom-d 49)
          _ (is (= [50 49 50] [(bal s2 "A" "alice" atom-d) (bal s2 "A" i/escrow-account atom-d) (bal s2 "B" "bob" voucher)]))
          s3a (i/send-packet s2 "B" "A" voucher 50 "bob" "alice")
          s3 (i/receive-packet s3a "B" "A" (only (i/packets-between s3a "B" "A")))
          _ (is (= [50 49 0] [(bal s3 "A" "alice" atom-d) (bal s3 "A" i/escrow-account atom-d) (bal s3 "B" "bob" voucher)]))
          ack (only (:in-acknowledgements (get s3 "B")))
          _ (is (= [false "transfer coins failed"] [(:success ack) (:error-message ack)]))
          s4 (i/receive-ack s3 "B" ack)]
      (is (= [50 49 50] [(bal s4 "A" "alice" atom-d) (bal s4 "A" i/escrow-account atom-d) (bal s4 "B" "bob" voucher)])))))

(deftest timeout
  (testing "TimeoutTest: alice's 50 ATOM are escrowed, the packet times out, and A
            unescrows them back"
    (let [s0 i/initial
          ab (fn [s] [(bal s "A" "alice" atom-d) (bal s "A" i/escrow-account atom-d)])
          _ (is (= [100 0] (ab s0)))
          s1 (i/send-packet s0 "A" "B" atom-d 50 "alice" "bob")
          _ (is (= [50 50] (ab s1)))
          s2 (i/timeout-packet s1 "A" "B" (only (i/packets-between s1 "A" "B")))
          _ (is (= [50 50] (ab s2)))
          s3 (i/receive-timeout s2 "A" (only (:in-timeouts (get s2 "A"))))]
      (is (= [100 0] (ab s3))))))

(deftest balance-non-negative
  (testing "BalanceNonNegative, by induction over every state of its type"
    ;; the prover is not asked: as with the ics20 bank's invariants it proves none (c7d.148)
    (let [r (check 'writ.spec-demo.quint-ics20-spec {:prove false})
          i (inv r 'balance-non-negative)]
      (is (:ok r) (:message r))
      (is (= :tested (:verdict i)))
      (is (empty? (:unstated i)) (pr-str (:unstated i))))))

(deftest balance-within-two-steps
  (testing "model checked to one step past init, as quint's CI verifies with
            --max-steps=1: BalanceNonNegative is not broken (alice's 40 sends, init and
            its start: 42 states)"
    (let [r (check 'writ.spec-demo.quint-ics20-mc-spec)
          i (inv r 'balance-non-negative)]
      (is (:ok r) (:message r))
      (is (= 42 (get-in r [:model-check :states])))
      (is (= :inconclusive (:verdict i)) (pr-str (dissoc i :trace)))
      (is (nil? (:trace i)))))
  (testing "a false law of its shape, that no user's ATOM drops below init's, is violated
            by one send of alice's"
    (let [r (check 'writ.spec-demo.quint-ics20-bad-spec)
          i (inv r 'balance-at-least-initial)
          [[outcome with]] (moves (:trace i))
          end (:value (last (:states (:trace i))))]
      (is (= :violated (:verdict i)))
      (is (= 1 (count (moves (:trace i)))))
      (is (= :send-packet outcome))
      (is (= "alice" (first (:users with))))
      (is (= (- 100 (:amount with)) (ts/get-balance-in end "A" "alice" i/atom-denom)))
      (is (= end (read-string (pr-str end))) "the trace is EDN"))))
