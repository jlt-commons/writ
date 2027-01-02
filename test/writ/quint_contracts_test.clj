(ns writ.quint-contracts-test
  "quint's examples (Apache-2.0, Copyright 2022-2025 Informal Systems) the conformance
  slices before left out, each with quint's verdict: language-features/counters.qnt
  (quint#1941), solidity/* (SimplePonzi, GradualPonzi, ERC20, SimpleAuction,
  icse23-fig7 lottery), cosmwasm/zero-to-hero/vote.qnt and cryptography/utxo.

  A `run` of the .qnt is a run of writ.run with each move given; an observation is a goal
  of writ.spec.model-search/explore, its run the shortest to it."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.quint-erc20 :as erc20]
            [writ.spec-demo.quint-erc20-mempool :as mempool]
            [writ.spec-demo.quint-erc20-mempool-spec :as mempool-spec]
            [writ.spec-demo.quint-erc20-spec :as erc20-spec]
            [writ.spec-demo.quint-gradual-ponzi :as gp]
            [writ.spec-demo.quint-gradual-ponzi-mc-spec :as gp-mc]
            [writ.spec-demo.quint-gradual-ponzi-spec]
            [writ.spec-demo.quint-lf-counters-mc-spec]
            [writ.spec-demo.quint-lf-counters-spec]
            [writ.spec-demo.quint-lottery :as lottery]
            [writ.spec-demo.quint-lottery-spec :as lottery-spec]
            [writ.spec-demo.quint-simple-auction-spec]
            [writ.spec-demo.quint-simple-ponzi-mc-spec :as sp-mc]
            [writ.spec-demo.quint-simple-ponzi-spec]
            [writ.spec-demo.quint-utxo-mc-spec :as utxo-mc]
            [writ.spec-demo.quint-utxo-spec]
            [writ.spec-demo.quint-vote :as vote]
            [writ.spec-demo.quint-vote-mc-spec :as vote-mc]
            [writ.spec-demo.quint-vote-spec]))

(defn- check
  ([s] (check s {}))
  ([s o] (spec/check s (merge {:seed 1 :adequacy false :cache false :more-trials false} o))))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- law [r nm] (first (filter #(= nm (str (:law %))) (:laws r))))

(defn- holds? [i] (contains? #{:proved :tested} (:verdict i)))

(defn- moves
  "The events of a trace: [event params]."
  [t]
  (vec (keep #(when (:env %) [(:outcome %) (:with %)]) (:states t))))

(defn- script
  "The run of target from input with the environment bringing moves, each [event params],
  in turn: {:end the error that stopped it, nil if none, :values the state after init and
  after each move}.  A spec whose runs never end stops once the moves are spent."
  [target input moves]
  (let [tr (atom nil)
        i (atom -1)
        end (try (run/run target {} input {:depth (+ 2 (count moves)) :record #(reset! tr %)
                                           :env (fn [_] (get moves (swap! i inc)))})
                 nil
                 (catch Exception e (ex-message e)))]
    {:end end
     :values (vec (keep #(when (and (= :step (:kind %)) (not= 'init (:step %))) (:value %)) (:states @tr)))}))

(defn- passes?
  "Did a scripted run take every move, stopping only once they were spent?"
  [r]
  (boolean (re-find #"waits for an event from outside, and none came" (str (:end r)))))

(defn- fails?
  "Did a scripted run refuse a move, as quint's `.fail()` expects?"
  [r]
  (boolean (re-find #"where its guard does not hold" (str (:end r)))))

(defn- goal
  "The values of the shortest run of spec s to a state meeting pred."
  [s pred]
  (let [g (ms/explore s {:goal #(let [v (:value %)] (and (map? v) (seq v) (pred v)))})]
    (is (= :found (get-in g [:termination :kind])) (pr-str (:termination g)))
    (mapv #(:value (nth (:states g) %)) ((:chain g) (get-in g [:termination :id])))))

;; --- language-features/counters.qnt ------------------------------------------------------

(deftest counters
  (testing "passingTest: n > 0 after any number of steps, proved over the unbounded states"
    (let [r (check 'writ.spec-demo.quint-lf-counters-spec)]
      (is (:ok r) (:message r))
      (is (= :proved (:verdict (inv r 'positive))))))
  (testing "run4: n < 5 is violated within its ten steps (quint#1941: quint test fails it), the
            shortest run 1, 2, 3, 6"
    (let [r (check 'writ.spec-demo.quint-lf-counters-mc-spec)
          i (inv r 'below-five)]
      (is (= :violated (:verdict i)))
      (is (= [1 2 3 6] (distinct (keep #(get-in % [:value :n]) (:states (:trace i))))))
      (is (= [:on-positive :on-positive :on-div-by-three] (mapv first (moves (:trace i)))))))
  (testing "run1 (1, 2, 3, 6, 3) and run2 (init, OnPositive twice, OnDivByThree, OnEven) are
            runs of step"
    (let [r (script 'writ.spec-demo.quint-lf-counters {}
                    [[:on-positive {}] [:on-positive {}] [:on-div-by-three {}] [:on-even {}]])]
      (is (passes? r) (:end r))
      (is (= [1 2 3 6 3] (mapv :n (:values r))))))
  (testing "run3: init and four steps, chosen as quint's simulator chooses"
    (let [tr (atom nil)]
      (is (thrown-with-msg? Exception #"took 5 steps"
            (run/run 'writ.spec-demo.quint-lf-counters {} {} {:depth 5 :env :simulate :seed 3 :record #(reset! tr %)})))
      (is (every? pos? (keep #(get-in % [:value :n]) (:states @tr))))))
  (testing "failingTest: after init, n == 0 and step is no action: no event is enabled at 1 with
            n == 0, and step's own guard refuses OnEven there"
    (is (fails? (script 'writ.spec-demo.quint-lf-counters {} [[:on-even {}]])))))

;; --- solidity/SimplePonzi ----------------------------------------------------------------

(deftest simple-ponzi
  (testing "noNegativeInv, proved by induction with the last investment never negative, the
            amount from -10 to the investor's balance plus 10"
    (let [r (check 'writ.spec-demo.quint-simple-ponzi-spec)]
      (is (:ok r) (:message r))
      (is (= :proved (:verdict (inv r 'investment-not-negative))))
      (is (= :proved (:verdict (inv r 'no-negative))))))
  (testing "with the amounts at their corners every reachable state is searched: noNegativeInv
            holds in each, and the game ends"
    (let [r (check 'writ.spec-demo.quint-simple-ponzi-mc-spec)]
      (is (= 45 (get-in r [:model-check :states])))
      (is (= :explored-all-reachable-states (get-in r [:model-check :termination :kind])))
      (is (= :proved (:verdict (inv r 'no-negative))))
      (is (= :failed (:status (law r "quint-simple-ponzi#deadlock"))))))
  (testing "noProgress: alice puts all she has in her own contract, and nobody can top it"
    (let [vs (goal 'writ.spec-demo.quint-simple-ponzi-mc-spec sp-mc/no-progress?)]
      (is (= {:current-investor "alice" :current-investment 10000} (:ponzi (peek vs))))))
  (testing "happyPathTest"
    (let [r (script 'writ.spec-demo.quint-simple-ponzi {}
                    [[:on-receive {:investor "bob" :amount 100}] [:on-receive {:investor "eve" :amount 110}]
                     [:on-receive {:investor "alice" :amount 121}]])
          end (peek (:values r))]
      (is (passes? r) (:end r))
      (is (= {:current-investor "alice" :current-investment 121} (:ponzi end)))
      (is (= 9979 (get-in end [:evm :balances "alice"])))
      (is (= 10011 (get-in end [:evm :balances "eve"])))))
  (testing "unhappyPathTest: 105 is under 110% of 100"
    (is (fails? (script 'writ.spec-demo.quint-simple-ponzi {}
                        [[:on-receive {:investor "bob" :amount 100}] [:on-receive {:investor "eve" :amount 105}]])))))

;; --- solidity/GradualPonzi ---------------------------------------------------------------

(deftest gradual-ponzi
  (testing "noNegativeInv, by induction with the contract able to pay what it owes (tested:
            the prover does not yet read every? over the vals of a Closed record, writ-c7d.127)"
    (let [r (check 'writ.spec-demo.quint-gradual-ponzi-spec)]
      (is (:ok r) (:message r))
      (is (= :proved (:status (law r "quint-gradual-ponzi:init"))))
      (is (holds? (inv r 'solvent)))
      (is (holds? (inv r 'no-negative)))))
  (testing "noBrokeInv is violated: bob invests all he has (brokeTest)"
    (let [r (check 'writ.spec-demo.quint-gradual-ponzi-mc-spec)
          i (inv r 'no-broke)
          end (:value (last (:states (:trace i))))]
      (is (= :violated (:verdict i)))
      (is (= [[:on-receive {:investor "bob" :amount (* 100 gp/minimum-investment)}]] (moves (:trace i))))
      (is (= 0 (get-in end [:evm :balances "bob"]) (get-in end [:ponzi :rewards "bob"])))))
  (testing "leftovers: an investment cut in three leaves the contract more than it owes"
    (let [end (peek (goal 'writ.spec-demo.quint-gradual-ponzi-mc-spec gp-mc/leftovers?))]
      (is (= 3 (count (get-in end [:ponzi :investors]))))
      (is (< (reduce + (vals (get-in end [:ponzi :rewards]))) (get-in end [:evm :balances "contract"])))))
  (testing "happyPathTest"
    (let [m gp/minimum-investment
          r (script 'writ.spec-demo.quint-gradual-ponzi {}
                    [[:on-receive {:investor "bob" :amount (* 10 m)}] [:on-receive {:investor "eve" :amount (* 2 m)}]
                     [:on-receive {:investor "alice" :amount (* 3 m)}] [:on-withdraw {:investor "alice"}]])
          [before-withdraw end] (take-last 2 (:values r))]
      (is (passes? r) (:end r))
      (is (= ["alice" "bob" "eve" "alice"] (get-in before-withdraw [:ponzi :investors])))
      (is (= (* 12 m) (get-in before-withdraw [:ponzi :rewards "alice"])))
      (is (= (* (+ 100 -3 12) m) (get-in end [:evm :balances "alice"])))))
  (testing "unhappyPathTest: an investment under the minimum"
    (is (fails? (script 'writ.spec-demo.quint-gradual-ponzi {}
                        [[:on-receive {:investor "bob" :amount gp/minimum-investment}]
                         [:on-receive {:investor "eve" :amount (dec gp/minimum-investment)}]])))))

;; --- solidity/ERC20 ----------------------------------------------------------------------

(deftest erc20
  (testing "totalSupplyInv, zeroAddressInv and noOverflowsInv, by induction, the prover on
            (writ-c7d.140: it spent minutes on the amounts' 101 cases)"
    (let [r (check 'writ.spec-demo.quint-erc20-spec)]
      (is (:ok r) (:message r))
      (is (= :proved (:status (law r "quint-erc20:init"))))
      (doseq [n '[total-supply zero-address no-overflows]]
        (is (holds? (inv r n)) (str n)))))
  (testing "transferTest: from arbitrary states, a transfer that succeeds moves the amount and
            nothing else, and keeps a valid state valid"
    (let [valid? #(and (erc20-spec/zero-address-empty? %) (erc20-spec/total-supply-correct? %) (erc20-spec/no-overflows? %))
          seed (atom 7)
          next! (fn [n] (mod (quot (swap! seed #(mod (+ (* % 1103515245) 12345) 2147483648)) 65536) n))
          draw #(next! 101)
          addr #(nth (sort erc20/addrs) (next! 4))]
      (dotimes [_ 200]
        (let [bs (into {} (for [a erc20/addrs] [a (draw)]))
              st {:balance-of bs :total-supply (reduce + (vals bs))
                  :allowance (into {} (for [a erc20/addrs] [a (into {} (for [b erc20/addrs] [b (draw)]))]))
                  :owner "alice"}
              sender (addr), to (addr), amount (draw)
              {:keys [state error returned-true]} (erc20/transfer st sender to amount)
              ob (:balance-of st), nb (:balance-of state)]
          (is (or (not (valid? st)) (not returned-true) (not= "" error)
                  (if (not= sender to)
                    (and (= (nb sender) (- (ob sender) amount)) (= (nb to) (+ (ob to) amount))
                         (every? #(or (= % sender) (= % to) (= (nb %) (ob %))) erc20/addrs))
                    (= nb ob))))
          (is (= (select-keys state [:allowance :owner :total-supply]) (select-keys st [:allowance :owner :total-supply])))
          (is (or (valid? state) (not (valid? st))))))))
  (testing "mempool transferFromWhileApproveInFlightTest: bob spends the allowance of 92 while
            alice's approve that lowers it to 9 waits, which the observation names"
    (let [r (script 'writ.spec-demo.quint-erc20-mempool {:sender "alice" :supply 91}
                    [[:submit-approve {:sender "alice" :spender "bob" :amount 92}]
                     [:submit-transfer-from {:sender "bob" :from "alice" :to "eve" :amount 54}]
                     [:submit-approve {:sender "alice" :spender "bob" :amount 9}]
                     [:commit {:tx (mempool/approve-tx "alice" "bob" 92)}]
                     [:commit {:tx (mempool/transfer-from-tx "bob" "alice" "eve" 54)}]])
          end (peek (:values r))]
      (is (passes? r) (:end r))
      (is (mempool-spec/transfer-from-while-approve-in-flight? end))
      (is (not-any? mempool-spec/transfer-from-while-approve-in-flight? (butlast (:values r))))
      (is (= 54 (get-in end [:erc20 :balance-of "eve"]))))))

;; --- solidity/SimpleAuction --------------------------------------------------------------

(deftest simple-auction
  ;; the .qnt has no step and no invariant: its three tests, from fixInit
  (testing "every event is taken by some run: a bid from 0..MAX_UINT of at most the bidder's 21,
            a contract's withdraw that keeps the supply"
    (let [r (check 'writ.spec-demo.quint-simple-auction-spec)]
      (is (:ok r) (:message r))
      (doseq [ev ["bid" "withdraw" "contract-withdraw" "auction-end" "next-block"]]
        (is (= :witnessed (:status (law r (str "quint-simple-auction:auction:" ev)))) ev))))
  (let [bal (fn [r a] (get-in (peek (:values r)) [:evm :balances a]))]
    (testing "bidWithdrawTest: alice, outbid, gets her 5 back"
      (let [r (script 'writ.spec-demo.quint-simple-auction {}
                      [[:bid {:sender "alice" :value 5}] [:bid {:sender "bob" :value 6}] [:withdraw {:sender "alice"}]])]
        (is (passes? r) (:end r))
        (is (= 21 (bal r "alice")))))
    (testing "bidNoWithdrawTest: alice, the highest bidder, has nothing to withdraw"
      (let [r (script 'writ.spec-demo.quint-simple-auction {}
                      [[:bid {:sender "alice" :value 5}] [:withdraw {:sender "alice"}]])]
        (is (passes? r) (:end r))
        (is (= 16 (bal r "alice")))
        (is (= "alice" (get-in (peek (:values r)) [:auction :highest-bidder])))))
    (testing "bidAuctionEndTest: the block time past the end, eve gets bob's 6"
      (let [r (script 'writ.spec-demo.quint-simple-auction {}
                      [[:bid {:sender "alice" :value 5}] [:bid {:sender "bob" :value 6}]
                       [:next-block {:next-time 17}] [:withdraw {:sender "alice"}] [:auction-end {}]])
            end (peek (:values r))]
        (is (passes? r) (:end r))
        (is (get-in end [:auction :ended]))
        (is (every? zero? (vals (get-in end [:auction :pending-returns]))))
        (is (= [21 15 27] (map #(bal r %) ["alice" "bob" "eve"])))))))

;; --- solidity/icse23-fig7 lottery --------------------------------------------------------

(deftest lottery
  (testing "every submit and commit is taken by some run, the amounts from 0..MAX_UINT"
    (let [r (check 'writ.spec-demo.quint-lottery-spec)]
      (is (:ok r) (:message r))
      (is (every? #(contains? #{:proved :witnessed :tested} (:status %)) (:laws r)))))
  (let [o "eve"
        tx lottery/tx]
    (testing "buyDrawTest"
      (let [r (script 'writ.spec-demo.quint-lottery {:sender o}
                      [[:submit-reset {:sender o}] [:commit {:t (tx "reset" o)}]
                       [:submit-buy {:sender "alice" :id 1 :amount 1000}] [:submit-buy {:sender "bob" :id 3 :amount 2000}]
                       [:commit {:t (tx "buy" "bob" :id 3 :amount 2000)}] [:commit {:t (tx "buy" "alice" :id 1 :amount 1000)}]
                       [:submit-enter-drawing-phase {:sender o}] [:commit {:t (tx "enterDrawingPhase" o)}]
                       [:submit-draw {:sender o :id 3}] [:commit {:t (tx "draw" o :id 3)}]
                       [:submit-claim-reward {:sender "bob"}] [:commit {:t (tx "claimReward" "bob")}]])
            end (peek (:values r))]
        (is (passes? r) (:end r))
        (is (= 3 (get-in end [:lottery :winning-id])))
        (is (= "success" (get-in end [:last-tx :status])))))
    (testing "buyFailureTest: bob's buy, committed after the drawing phase, fails"
      (let [r (script 'writ.spec-demo.quint-lottery {:sender o}
                      [[:submit-reset {:sender o}] [:commit {:t (tx "reset" o)}]
                       [:submit-buy {:sender "alice" :id 1 :amount 1000}] [:commit {:t (tx "buy" "alice" :id 1 :amount 1000)}]
                       [:submit-enter-drawing-phase {:sender o}] [:submit-buy {:sender "bob" :id 3 :amount 2000}]
                       [:commit {:t (tx "enterDrawingPhase" o)}] [:commit {:t (tx "buy" "bob" :id 3 :amount 2000)}]])]
        (is (passes? r) (:end r))
        (is (= "drawing" (get-in (peek (:values r)) [:last-tx :status])))))
    (testing "lotteryMultiBuyTest: bob front-runs the draw with a multiBuy of the winning id, the
              paper's atomicity violation, and the run reaches buyInDrawing"
      (let [r (script 'writ.spec-demo.quint-lottery {:sender o}
                      [[:submit-enter-drawing-phase {:sender o}] [:commit {:t (tx "enterDrawingPhase" o)}]
                       [:submit-draw {:sender o :id 3}]
                       [:submit-multi-buy {:sender "bob" :id-map {0 3 1 1 2 1 3 1} :amount-map {0 2000 1 0 2 0 3 0} :n-tickets 1}]
                       [:commit {:t (tx "multiBuy" "bob" :ids [3] :amounts [2000])}]
                       [:commit {:t (tx "draw" o :id 3)}]])
            vs (:values r)]
        (is (passes? r) (:end r))
        (is (= [false false false false false true false] (mapv lottery-spec/buy-in-drawing? vs)))
        (is (= {:tickets {"bob" {3 2000}} :winning-id 3 :drawing-phase true :owner o} (:lottery (peek vs))))))))

;; --- cosmwasm/zero-to-hero/vote.qnt ------------------------------------------------------

(deftest vote-tests
  ;; module tests: each run calls the contract's fns
  (let [cs0 {:config {:admin "__UNINIT__"} :polls {} :ballots {}}
        info {:sender "addr1"}
        cs (#'vote/instantiate cs0 info {:admin vote/none})
        create (fn [cs id opts] (#'vote/execute-create-poll cs info id "What's your favourite Cosmos coin?" opts))
        coins ["Cosmos Hub" "Juno" "Osmosis"]]
    (is (= "addr1" (get-in cs [:config :admin])) "test_instantiate")
    (is (= "" (:error (create cs "some_id" coins))) "test_execute_create_poll_valid")
    (is (not= "" (:error (create cs "some_id" (mapv str (range 1 12))))) "test_execute_create_poll_invalid")
    (let [c (:cs (create cs "some_id" coins))
          v1 (#'vote/execute-vote c info "some_id" "Juno")
          v2 (#'vote/execute-vote (:cs v1) info "some_id" "Osmosis")]
      (is (= "" (:error v1) (:error v2)) "test_execute_vote_valid")
      (is (not= "" (:error (#'vote/execute-vote c info "some_id" "DVPN"))) "test_execute_vote_invalid"))
    (let [c (:cs (create (:cs (create cs "some_id_1" coins)) "some_id_2" ["Red" "Green" "Blue"]))]
      (is (= 2 (count (:polls (#'vote/query-all-polls c)))) "test_query_all_polls"))
    (let [c (:cs (create cs "some_id_1" coins))]
      (is (= [1 0] [(count (:poll (#'vote/query-poll c "some_id_1"))) (count (:poll (#'vote/query-poll c "some_id_not_exist")))])
          "test_query_poll")
      (let [c (:cs (#'vote/execute-vote c info "some_id_1" "Juno"))]
        (is (= [1 0] [(count (:vote (#'vote/query-vote c "addr1" "some_id_1"))) (count (:vote (#'vote/query-vote c "addr2" "some_id_2")))])
            "test_query_vote")))))

(deftest vote-state
  (testing "alwaysAdmin, by induction over the module's constants"
    (let [r (check 'writ.spec-demo.quint-vote-spec)]
      (is (:ok r) (:message r))
      (is (holds? (inv r 'always-admin)))))
  (testing "two users, one poll, two options: every reachable state searched, alwaysAdmin holds"
    (let [r (check 'writ.spec-demo.quint-vote-mc-spec)]
      (is (:ok r) (:message r))
      (is (= 154 (get-in r [:model-check :states])))
      (is (= :proved (:verdict (inv r 'always-admin))))))
  (testing "ballotsMismatchPolls: alice votes, the poll is created again, bob votes; the poll
            counts one vote for o1, the ballots two"
    (let [end (peek (goal 'writ.spec-demo.quint-vote-mc-spec vote-mc/ballots-mismatch-polls?))]
      (is (= [["o1" 1]] (get-in end [:polls "p1" :options])))
      (is (= 2 (count (:ballots end))))))
  (testing "someBallotNegative: alice votes again on a poll created again over her ballot"
    (let [end (peek (goal 'writ.spec-demo.quint-vote-mc-spec vote-mc/some-ballot-negative?))]
      (is (some (fn [[_ n]] (neg? n)) (get-in end [:polls "p1" :options]))))))

;; --- cryptography/utxo -------------------------------------------------------------------

(deftest utxo
  (testing "constant_supply, by induction over the ledgers whose UTXOs add up to the supply"
    (let [r (check 'writ.spec-demo.quint-utxo-spec)]
      (is (:ok r) (:message r))
      (is (holds? (inv r 'constant-supply)))))
  (testing "with the amounts from {1 50 100}, constant_supply holds within 2 steps"
    (let [r (check 'writ.spec-demo.quint-utxo-mc-spec)]
      (is (= :inconclusive (:verdict (inv r 'constant-supply))))
      (is (= {:kind :reached-depth-bound :depth 3} (get-in r [:model-check :termination])))))
  (testing "bad_supply_changes: Alice sends Bob 1 twice, two UTXOs of one value"
    (let [end (peek (goal 'writ.spec-demo.quint-utxo-mc-spec #(not= 100 (utxo-mc/token-supply-bad (:state %)))))]
      (is (= [["Alice" "Bob" 1 true] ["Alice" "Bob" 1 true]] (mapv (juxt :sender :receiver :amount :success) (:history end))))
      (is (= 100 (utxo-mc/token-supply (:state end))))
      (is (= 99 (utxo-mc/token-supply-bad (:state end)))))))
