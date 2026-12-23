(ns writ.quint-games-test
  "quint's examples (Apache-2.0, Copyright 2022-2024 Informal Systems) the conformance
  slices before left out, each with quint's verdict: puzzles/river and puzzles/prisoners,
  games/rock_paper_scissors, games/secret-santa (its three steps), games/mafia_werewolf,
  language-features/nondetEx and tutorials/coin."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec.liveness :as lv]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.quint-coin-mc-spec]
            [writ.spec-demo.quint-coin-spec]
            [writ.spec-demo.quint-coin-unchecked-spec]
            [writ.spec-demo.quint-mafia-spec]
            [writ.spec-demo.quint-nondet-ex-spec]
            [writ.spec-demo.quint-prisoners-spec]
            [writ.spec-demo.quint-prisoners-unfair-spec]
            [writ.spec-demo.quint-river-spec]
            [writ.spec-demo.quint-rps-spec]
            [writ.spec-demo.quint-secret-santa :as ss]
            [writ.spec-demo.quint-secret-santa-redraw-spec :as redraw]
            [writ.spec-demo.quint-secret-santa-reset-spec]
            [writ.spec-demo.quint-secret-santa-spec]))

(defn- check
  ([s] (check s {}))
  ([s o] (spec/check s (merge {:seed 1 :adequacy false :cache false} o))))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- law [r nm] (first (filter #(= nm (str (:law %))) (:laws r))))

(defn- holds? [i] (contains? #{:proved :tested} (:verdict i)))

(defn- moves
  "The events of a violation's trace: [event params]."
  [i]
  (vec (keep #(when (:env %) [(:outcome %) (:with %)]) (:states (:trace i)))))

(defn- every-state
  "The values of every state reachable in spec s (all of them: the search must finish)."
  [s]
  (let [g (ms/explore s {:max-states 100000})]
    (assert (= :explored-all-reachable-states (get-in g [:termination :kind])) (pr-str (:termination g)))
    (keep #(let [v (:value %)] (when (and (map? v) (seq v)) v)) (:states g))))

(deftest river
  ;; quint run river.qnt --invariant safety / consistency; --observation=solved
  (let [s 'writ.spec-demo.quint-river-spec
        r (check s)]
    (is (:ok r) (:message r))
    (is (= 21 (get-in r [:model-check :states])))
    (is (= :explored-all-reachable-states (get-in r [:model-check :termination :kind])))
    (is (holds? (inv r 'safety)))
    (is (holds? (inv r 'consistency)))
    (testing "solved is reached: the shortest run is the puzzle's seven crossings"
      (let [g (ms/explore s {:goal #(let [v (:value %)] (and (set? (:origin v)) (empty? (:origin v)) (empty? (:boat v))))})
            vs (map #(:value (nth (:states g) %)) ((:chain g) (get-in g [:termination :id])))
            boats (keep #(not-empty (:boat %)) vs)]
        (is (= :found (get-in g [:termination :kind])))
        (is (= #{"wolf" "goat" "cabbage" "farmer"} (:destination (last vs))))
        (is (= 7 (count boats)))
        (testing "the goat crosses first and last"
          (is (= #{"farmer" "goat"} (first boats) (last boats))))))))

(deftest prisoners
  ;; prisoners3 (A counts): countInv and safetyInv hold.  quint's done is count == 5,
  ;; Prisoners.tla's Done count = 4; quint checks no temporal property
  (let [s 'writ.spec-demo.quint-prisoners-spec
        r (check s)]
    (is (= 74 (get-in r [:model-check :states])))
    (doseq [n '[count-inv safety-inv tla-safety]]
      (is (holds? (inv r n)) (str n)))
    (testing "quint's liveness, eventually(done), is violated under the fairness: with switch A
              down at the start the count stops at 4"
      (is (= :failed (:status (law r "quint-prisoners#temporal:liveness"))))
      (let [t (lv/lasso-trace (str s) "liveness" {:a-up false :b-up false} 30)]
        (is (some? (:loop t)))
        (is (every? #(not= 5 (get-in % [:value :count])) (:states t)))))
    (testing "Prisoners.tla's Liveness, <>Done with its Done, holds under the fairness from
              every initial state"
      (doseq [a [false true], b [false true]]
        (is (= :holds (:verdict (lv/search (str s) "tla-liveness" {:a-up a :b-up b} 30 {}))) (str a b))))
    (testing "and is violated without it: the counter need never come in"
      (let [s 'writ.spec-demo.quint-prisoners-unfair-spec
            r (check s)]
        (is (= :failed (:status (law r "quint-prisoners#temporal:tla-liveness"))))))))

(deftest rock-paper-scissors
  ;; quint verify play_rock_paper_scissors.qnt --invariant winInv
  (let [r (check 'writ.spec-demo.quint-rps-spec)]
    (is (:ok r) (:message r))
    (is (= 20 (get-in r [:model-check :states])))
    (is (= :proved (:verdict (inv r 'win-inv))))))

(defn- no-self-santa? [v] (every? (fn [[s r]] (not= s r)) (:recipient v)))

(defn- everyone-gets-one? [v] (or (seq (:bowl v)) (= ss/participants (set (vals (:recipient v))))))

(deftest secret-santa
  ;; secret_santa.qnt, quint_team_secret_santa (five participants), and its blog post
  (testing "step: someone draws themselves and the next draw is fine, so inv breaks"
    (let [s 'writ.spec-demo.quint-secret-santa-spec
          r (check s)
          i (inv r 'inv)
          [[_ first-draw] [_ next-draw]] (moves i)]
      (is (= :violated (:verdict i)))
      (is (= 2 (count (moves i))))
      (is (= (:santa first-draw) (:recipient first-draw)))
      (is (not= (:santa next-draw) (:recipient next-draw)))
      (testing "everyone_gets_a_santa holds in every one of the reachable states"
        (let [vs (every-state s)]
          (is (= 2560 (count vs)))
          (is (every? everyone-gets-one? vs))))))
  (testing "step_with_redraw: Gabriela, who memorizes, finds out someone's Santa"
    (let [s 'writ.spec-demo.quint-secret-santa-redraw-spec
          r (check s)]
      (is (= :violated (:verdict (inv r 'safe-from-memorizers))))
      (is (= :redraw (first (peek (moves (inv r 'safe-from-memorizers))))))
      (testing "the last to draw drawing themselves: nothing is enabled"
        (is (= :failed (:status (law r "quint-secret-santa#deadlock")))))
      (testing "inv and everyone_gets_a_santa hold in every reachable state"
        (let [vs (every-state s)]
          (is (= 39380 (count vs)))
          (is (every? everyone-gets-one? vs))
          (is (every? #(or (not= :ok (:last-draw %)) (no-self-santa? %)) vs))
          (is (some redraw/finds-out-a-santa? vs))))))
  (testing "step_with_reset: inv and safe_from_memorizers hold (quint run --step=step_with_reset)"
    (let [r (check 'writ.spec-demo.quint-secret-santa-reset-spec)]
      (is (:ok r) (:message r))
      (is (= 1321 (get-in r [:model-check :states])))
      (doseq [n '[everyone-gets-a-santa inv safe-from-memorizers]]
        (is (holds? (inv r n)) (str n))))))

(deftest mafia
  ;; play_mafia (three players): correct_game_status and win_ratio hold
  (let [r (check 'writ.spec-demo.quint-mafia-spec)]
    (is (:ok r) (:message r))
    (is (= 48 (get-in r [:model-check :states])))
    (is (= :explored-all-reachable-states (get-in r [:model-check :termination :kind])))
    (is (holds? (inv r 'correct-game-status)))
    (is (holds? (inv r 'win-ratio)))))

(deftest mafia-kernel
  ;; its init builds the players by into/for, which the kernel now models (writ-c7d.43): both
  ;; certificates, init:ready among their laws, are kernel-checked (35 s)
  (let [r (check 'writ.spec-demo.quint-mafia-spec {:kernel {}})]
    (doseq [n '[correct-game-status win-ratio]]
      (is (= :proved (:verdict (inv r n))) (str n))
      (is (= :kernel-checked (get-in (inv r n) [:kernel :status])) (pr-str (:kernel (inv r n)))))))

(deftest nondet-ex
  ;; nondetEx.qnt: mirrorInv must be an invariant, deltaChanges must be observed, and
  ;; mirrorTest passes
  (let [s 'writ.spec-demo.quint-nondet-ex-spec
        r (check s {:more-trials false})]
    (is (:ok r) (:message r))
    (testing "mirrorInv over the unbounded states, by induction"
      (is (= :proved (:verdict (inv r 'mirror-inv)))))
    (testing "deltaChanges: found after one step that draws another v"
      (let [g (ms/explore s {:goal #(let [v (:value %)] (and (contains? v :delta) (not= (:delta v) (:old-delta v))))})
            v (:value (nth (:states g) (get-in g [:termination :id])))]
        (is (= :found (get-in g [:termination :kind])))
        (is (not= (:delta v) (:old-delta v)))))
    (testing "mirrorTest: init, two steps, then mirrorInv"
      (let [tr (atom nil)
            n (atom 0)]
        (is (thrown-with-msg? Exception #"took 3 steps"
              (run/run 'writ.spec-demo.quint-nondet-ex {} {:v 1}
                       {:depth 3 :record #(reset! tr %)
                        :env (fn [_] [:step {:v (get [2 3] (dec (swap! n inc)))}])})))
        (let [end (:value (peek (:states @tr)))]
          (is (= {:x 6 :y -6 :delta 3 :old-delta 2} end))
          (is (= (:y end) (- (:x end)))))))))

(deftest coin
  ;; coin.qnt: balancesRangeInv holds; the .qnt's totalSupplyDoesNotOverflowInv is found
  ;; violated by quint's simulator
  (testing "balancesRangeInv, by induction over every balance: the init, mint and send
            obligations are proved (writ-c7d.127)"
    (let [r (check 'writ.spec-demo.quint-coin-spec {:more-trials false})]
      (is (:ok r) (:message r))
      (doseq [o (:obligations (inv r 'balances-range))]
        (is (= :proved (:status o)) (str (:law o))))))
  (testing "with mint not checking the new balance fits, its obligation is not proved"
    (let [r (check 'writ.spec-demo.quint-coin-unchecked-spec {:more-trials false})
          o (first (filter #(re-find #"coin:mint" (str (:law %))) (:obligations (inv r 'balances-range))))]
      (is (not (:ok r)))
      (is (= :failed (:status o)) (pr-str o))))
  (testing "totalSupplyDoesNotOverflowInv: two mints, one of MAX_UINT, and the sum is past it"
    (let [r (check 'writ.spec-demo.quint-coin-mc-spec {:more-trials false})
          i (inv r 'total-supply-fits)
          end (:value (last (:states (:trace i))))
          max-uint writ.spec-demo.quint-coin/max-uint]
      (is (= :violated (:verdict i)))
      (is (= [:mint :mint] (map first (moves i))))
      (is (some #(= max-uint (:amount (second %))) (moves i)))
      (is (every? #(<= 0 % max-uint) (vals (:balances end))))
      (is (< max-uint (reduce + (vals (:balances end))))))))
