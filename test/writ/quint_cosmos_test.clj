(ns writ.quint-cosmos-test
  "quint's examples/cosmos (Apache-2.0, Copyright 2022-2023 Informal Systems) with their
  verdicts: bank/bankTest.qnt, ics20/bank.qnt's bankTests and ics20/denomTrace.qnt.

  The .qnt's runs call its actions with amounts outside what the specs here draw, so they
  are run as the code's fns in turn, each action's state the next one's."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.quint-cosmos-bank :as bank]
            [writ.spec-demo.quint-cosmos-bank-spec :as bank-spec]
            [writ.spec-demo.quint-denom-trace :as dt]
            [writ.spec-demo.quint-denom-trace-spec :as dt-spec]
            [writ.spec-demo.quint-ics20-bank :as ib]
            [writ.spec-demo.quint-ics20-bank-spec :as ib-spec]
            [writ.spec.nondet :as nd]))

(defn- check
  ([s] (check s {}))
  ([s o] (spec/check s (merge {:seed 1 :adequacy false :cache false :more-trials false} o))))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- holds? [i] (contains? #{:proved :tested} (:verdict i)))

(defn- moves [t] (vec (keep #(when (:env %) [(:outcome %) (:with %)]) (:states t))))

(defn- start [ns-sym] (second (@(ns-resolve ns-sym 'init) {})))

;; --- cosmos/bank -------------------------------------------------------------------------

(deftest cosmos-bank
  (testing "totalSupplyInv (a val the .qnt states, which quint's CI checks no verdict of) is
            violated: donkeykong is sent -1 banana and -1 burger, then sends -1 banana, and
            his burger balance, not positive, is dropped"
    (let [r (check 'writ.spec-demo.quint-cosmos-bank-spec)
          i (inv r 'total-supply)
          end (:value (last (:states (:trace i))))]
      (is (= :violated (:verdict i)))
      (is (= 3 (count (moves (:trace i)))))
      (is (every? #(= -1 (:amt (second %))) (moves (:trace i))))
      (is (not= (get-in end [:supply "burger"]) (bank-spec/sum-for-denom end "burger")))))
  (testing "getAllBalancesTest"
    (let [ctx (bank/state->ctx (start 'writ.spec-demo.quint-cosmos-bank) 0)]
      (is (= {"banana" 10000 "burger" 10000} (bank/get-all-balances ctx "king")))
      (is (= {} (bank/get-all-balances ctx "donkeykong")))))
  (testing "sendTest"
    (let [s1 (bank/bank-send (start 'writ.spec-demo.quint-cosmos-bank) "king" "donkeykong" {"banana" 2000})
          s2 (bank/bank-send s1 "donkeykong" "peaches" {"burger" 1000})]
      (is (= {"banana" 8000 "burger" 10000} (get-in s1 [:balances "king"])))
      (is (= {"banana" 2000} (get-in s1 [:balances "donkeykong"])))
      (is (= "invalid coins or insufficient funds" (:last-error s2)))
      (is (= (:balances s1) (:balances s2))))))

;; --- cosmos/ics20/bank.qnt ---------------------------------------------------------------

(deftest ics20-bank
  (testing "NonExistantAccountsOrCoinsAreZero and BalanceNonNegative, by induction, each
            obligation over every Int amount"
    ;; the prover proves none of the six and costs memory doing it (writ-c7d.148)
    (let [r (check 'writ.spec-demo.quint-ics20-bank-spec {:prove false})]
      (is (:ok r) (:message r))
      (doseq [n '[non-existant-accounts-or-coins-are-zero balance-non-negative]]
        (is (holds? (inv r n)) (str n))
        (is (empty? (:unstated (inv r n))) (pr-str (:unstated (inv r n)))))))
  (let [s0 (start 'writ.spec-demo.quint-ics20-bank)
        atom-d {:base-denom "atom" :path []}
        eth {:base-denom "eth" :path []}
        bal (fn [s a d] (ib-spec/balance-of s a d))]
    (testing "the initial state"
      (is (not (:error s0)))
      (is (= [10 10 10 0 0 0 0 0] (for [[a d] [["alice" atom-d] ["bob" atom-d] ["charlie" atom-d] ["alice" eth]
                                               ["bob" eth] ["charlie" eth] ["noAccount" atom-d] ["noAccount" eth]]]
                                    (bal s0 a d)))))
    (testing "mintTransferBurnAtomsTest"
      (let [s1 (ib/mint s0 "alice" atom-d 15)
            s2 (ib/burn s1 "bob" atom-d 6)
            s3 (ib/mint s2 "charlie" eth 6)
            s4 (ib/transfer s3 "charlie" "bob" eth 4)]
        (is (not-any? :error [s1 s2 s3 s4]))
        (is (= [25 10 10] (map #(bal s1 % atom-d) ["alice" "bob" "charlie"])))
        (is (= [25 4 10] (map #(bal s2 % atom-d) ["alice" "bob" "charlie"])))
        (is (= [0 0 6] (map #(bal s3 % eth) ["alice" "bob" "charlie"])))
        (is (= [0 4 2] (map #(bal s4 % eth) ["alice" "bob" "charlie"])))
        (is (= [25 4 10] (map #(bal s4 % atom-d) ["alice" "bob" "charlie"])))))
    (testing "burnOverBalanceTest"
      (let [s1 (ib/burn s0 "alice" atom-d 10)]
        (is (not (:error s1)))
        (is (= [0 10 10] (map #(bal s1 % atom-d) ["alice" "bob" "charlie"])))
        (is (:error (ib/burn s1 "bob" atom-d 11)))))
    (testing "transferOverBalanceTest"
      (let [s1 (ib/transfer s0 "alice" "bob" atom-d 10)]
        (is (not (:error s1)))
        (is (= [0 20 10] (map #(bal s1 % atom-d) ["alice" "bob" "charlie"])))
        (is (:error (ib/transfer s1 "bob" "charlie" atom-d 21)))))
    (testing "mintNegativeTest"
      (let [s1 (ib/mint s0 "alice" atom-d 0)]
        (is (not (:error s1)))
        (is (= [10 10 10] (map #(bal s1 % atom-d) ["alice" "bob" "charlie"])))
        (is (:error (ib/mint s1 "alice" atom-d -1)))))))

;; --- cosmos/ics20/denomTrace.qnt ---------------------------------------------------------

(deftest denom-trace
  (testing "properChannelsTests' simulationTest: after the six transfers the trace is empty,
            in every reachable state, from each of the 216 topologies"
    (let [proper (set (filter dt-spec/channel-names-unique-per-chain?
                              (nd/items (nd/maps-of dt/chains (nd/maps-of dt/chains dt-spec/channel-names)))))]
      (is (= 216 (count proper)))
      (is (= proper (set (for [a dt-spec/proper-rows, b dt-spec/proper-rows, c dt-spec/proper-rows]
                           {"A" a "B" b "C" c})))))
    (let [r (check 'writ.spec-demo.quint-denom-trace-spec)]
      (is (= 1730 (get-in r [:model-check :states])))
      (is (= :proved (:verdict (inv r 'back-home))))))
  (testing "randomChannelsTests: over any topology simulationTest fails for 1458 of the
            19683, none of them one whose channel names are unique per chain"
    (let [bad (->> (nd/items (nd/maps-of dt/chains (nd/maps-of dt/chains dt-spec/channel-names)))
                   (filter #(seq (get-in (reduce (fn [s _] (dt/step s)) (dt/start %) (range 6)) [:trace :path]))))]
      (is (= 1458 (count bad)))
      (is (not-any? dt-spec/channel-names-unique-per-chain? bad))))
  (testing "denomTraceTest's transferTest, over its topology"
    (let [topology {"A" {"B" "channelToB" "C" "channelToC"}
                    "B" {"A" "channelToA" "C" "channelToC"}
                    "C" {"A" "channelToA" "B" "channelToB"}}
          hop (fn [c] {:port "transfer" :channel c})
          paths (reductions (fn [t [from to]] (#'dt/transfer t topology from to))
                            {:base-denom "denom" :path []}
                            dt/transfer-sequence)]
      (is (= [[] [(hop "channelToA")] [(hop "channelToB") (hop "channelToA")]
              [(hop "channelToC") (hop "channelToB") (hop "channelToA")]
              [(hop "channelToB") (hop "channelToA")] [(hop "channelToA")] []]
             (mapv :path paths))))))
