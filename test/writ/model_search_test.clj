(ns writ.model-search-test
  "The explicit-state search of a behaviour spec, against quint's numbers (Apache-2.0,
  Copyright 2022 Informal Systems): Veil's state counts and per-action statistics."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.two-phase-mc-spec]
            [writ.spec-demo.counter-mc-spec]
            [writ.spec-demo.counter-mc-bounded-spec]))

(deftest two-phase-commit-matches-veil
  (let [g (ms/explore 'writ.spec-demo.two-phase-mc-spec {})]
    (testing "Veil explores 288 states (two_phase_commit_ok.out); writ one more, the input at `init`"
      (is (= 289 (count (:states g))))
      (is (= 288 (count (filter #(= 'system (:step %)) (:states g))))))
    (is (= :explored-all-reachable-states (get-in g [:termination :kind])))
    (is (= 11 (get-in g [:stats :diameter])))
    (testing "statesGenerated per action, as Veil counts them"
      (is (= {:prepare 156 :abort 696 :commit 24 :decide-commit 1 :decide-abort 64 :add-prepared 96}
             (into {} (for [[{:keys [event]} {:keys [states-generated]}] (get-in g [:stats :action-stats])
                            :when event]
                        [event states-generated])))))
    (is (empty? (:deadlocks g)))))

(deftest a-state-constraint-bounds-the-search
  (let [g (ms/explore 'writ.spec-demo.counter-mc-spec {:constraint (fn [s x _] (or (not= 'system s) (< x 5)))})]
    (testing "quint's belowFive leaves 5 states of the counter (integration-tests/veil.md)"
      (is (= 5 (count (filter #(= 'system (:step %)) (:states g)))))
      (is (= 1 (:constrained g))))
    (testing "a state whose successors the constraint left out is not deadlocked"
      (is (empty? (:deadlocks g))))))

(deftest max-steps-and-max-states-bound-the-search
  (is (= :reached-depth-bound (get-in (ms/explore 'writ.spec-demo.counter-mc-spec {:max-steps 3}) [:termination :kind])))
  (is (= :max-states (get-in (ms/explore 'writ.spec-demo.counter-mc-spec {:max-states 10}) [:termination :kind]))))

(deftest a-goal-stops-at-the-shortest-run
  (let [g (ms/explore 'writ.spec-demo.counter-mc-bounded-spec {:goal #(= 2 (:value %))})
        id (get-in g [:termination :id])]
    (is (= :found (get-in g [:termination :kind])))
    (is (= 2 (:value (nth (:states g) id))))
    (is (= [0 1 2 3] ((:chain g) id)))))

(deftest the-key-tells-apart-what-equality-merges
  (is (not= (ms/state-key [1 2]) (ms/state-key '(1 2))))
  (is (not= (ms/state-key 1) (ms/state-key 1.0)))
  (testing "a map's order is the code's to see, so two orders are two states"
    (is (not= (ms/state-key (array-map :a 1 :b 2)) (ms/state-key (array-map :b 2 :a 1)))))
  (is (= (ms/state-key {:a [1 #{2}]}) (ms/state-key {:a [1 #{2}]}))))
