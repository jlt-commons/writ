(ns writ.model-search-test
  "The explicit-state search of a behaviour spec, against quint's numbers (Apache-2.0,
  Copyright 2022 Informal Systems): Veil's state counts and per-action statistics."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.two-phase-mc-spec]
            [writ.spec-demo.counter-mc-spec]
            [writ.spec-demo.counter-mc-bounded-spec]))

(defrecord Pt [a b])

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
  (is (not= (ms/state-key {:a 1}) (ms/state-key (sorted-map :a 1))))
  (is (not= (ms/state-key #{1}) (ms/state-key (sorted-set 1))))
  (is (= (ms/state-key {:a [1 #{2}]}) (ms/state-key {:a [1 #{2}]})))
  (testing "and one NaN is the same state as another, which = does not say"
    (is (= (ms/state-key {:a [1 ##NaN]}) (ms/state-key {:a [1 ##NaN]})))))

(deftest the-key-of-an-unordered-collection-is-its-entries-not-their-order
  ;; Jolt need not give one map the same iteration order twice (writ-r5m: an eval'd fn's map
  ;; literal came back in another order later in the run), so a state's key is = on maps and
  ;; sets, not the order they happen to iterate in
  (let [m1 (array-map :clock 0 :req 1 :ack 2 :network 3 :crit #{})
        m2 (array-map :req 1 :crit #{} :ack 2 :clock 0 :network 3)]
    (is (= m1 m2))
    (is (not= (keys m1) (keys m2)))
    (is (= (ms/state-key m1) (ms/state-key m2)))
    (is (= (ms/state-key [:ready m1]) (ms/state-key [:ready m2])))
    (is (= (ms/state-key {1 m1, "x" [m2]}) (ms/state-key (array-map "x" [m1] 1 m2)))))
  (testing "a hash map and an array map of the same entries"
    (let [big (zipmap (range 20) (range 20))]
      (is (= (ms/state-key big) (ms/state-key (apply array-map (mapcat identity (reverse (seq big)))))))
      (is (not= (ms/state-key big) (ms/state-key (into (sorted-map) big))) "a sorted map stays apart")))
  (testing "sets, with mixed kinds of items"
    (is (= (ms/state-key (hash-set :a 1 "b" [2] nil 1.5)) (ms/state-key (set (reverse [:a 1 "b" [2] nil 1.5]))))))
  (testing "a record's extra keys"
    (is (= (ms/state-key (assoc (->Pt 1 2) :z 3 :y 4)) (ms/state-key (assoc (->Pt 1 2) :y 4 :z 3))))))

(deftest a-search-keys-a-shared-collection-once
  ;; a step that changes one var of a big state shares the rest with the state before it;
  ;; keying the whole state anew for every successor sorted every set in it again, 20 ms a
  ;; state of quint's Tendermint (writ-c7d.146)
  (let [shared (set (for [i (range 50)] {:src i :round (mod i 5)}))
        a {:msgs shared :step 0}
        b {:msgs shared :step 1}]
    (testing "inside a search's scope, a collection met again is keyed by the key it had"
      (ms/with-state-keys
        (fn []
          (let [ka (ms/state-key a) kb (ms/state-key b)]
            (is (identical? (ms/state-key shared) (ms/state-key shared)))
            (is (identical? ka (ms/state-key a)))
            (is (not= ka kb))
            (is (= ka (ms/state-key {:step 0 :msgs (set (reverse (seq shared)))})) "an equal copy keys alike")))))
    (testing "and the keys are those outside it, which tell apart what = merges"
      (let [outside (ms/state-key a)]
        (ms/with-state-keys
          (fn []
            (is (= outside (ms/state-key a)))
            (is (not= (ms/state-key [1 2]) (ms/state-key '(1 2))))
            (is (not= (ms/state-key #{[1]}) (ms/state-key #{'(1)})))))))))

(deftest the-states-are-in-depth-order
  (testing "ids go by depth, and the order is the same on each search (graph-of sorts a
            layer at a time, writ-c7d.151)"
    (let [g (ms/explore 'writ.spec-demo.two-phase-mc-spec {})
          ds (map :depth (:states g))]
      (is (= (range (count (:states g))) (map :id (:states g))))
      (is (= (sort ds) ds))
      (is (= (map (juxt :step :value) (:states g))
             (map (juxt :step :value) (:states (ms/explore 'writ.spec-demo.two-phase-mc-spec {}))))))))
