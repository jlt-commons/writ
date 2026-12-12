(ns writ.nondet-test
  "writ.spec.nondet against quint's own tests of it: evaluator/tests/picker_tests.rs
  (Apache-2.0, Copyright 2022 Informal Systems), each `init` that picks one value with
  `nondet v = S.oneOf()` from the generator in state 0x42, and the retry and `any`
  semantics of nondet.rs and builtins.rs."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec.nondet :as nd]))

(defn- init-pick
  "quint's `action init = { nondet v = S.oneOf() x' = v }` from state seed: the v it picks."
  ([s] (init-pick s 0x42))
  ([s seed]
   (let [r (nd/rng seed), out (atom ::none)]
     (is (true? (nd/one-of r s (fn [v] (reset! out v) true))))
     @out)))

(deftest set-pick
  ;; picker_tests.rs set_pick_test
  (is (= 3 (init-pick #{1 2 3}))))

(deftest interval-pick
  ;; picker_tests.rs interval_pick_test
  (is (= 5 (init-pick (nd/interval 5 8)))))

(deftest nested-set-of-maps-pick
  ;; picker_tests.rs nested_set_of_maps_pick_test (issue #1736): picking a map of maps
  ;; runs and gives a value of the range.  quint gives "y"; its sets iterate in hash order
  ;; and its MapSet picks a nested range from the enumerated set by one index, where here
  ;; sets iterate sorted and a nested range is picked by its own bounds, so the item drawn
  ;; differs while the draws are the same.
  (let [m (init-pick (nd/maps-of #{"a" "b" "c"} (nd/maps-of #{2 3 4} #{"x" "y"})))]
    (is (= #{"a" "b" "c"} (set (keys m))))
    (is (contains? #{"x" "y"} (get-in m ["a" 2])))))

(deftest powerset-large-set-pick
  ;; picker_tests.rs powerset_large_set_pick_test and powerset_very_large_set_pick_test:
  ;; a base of 64 items or more is picked once, by a big index, without overflow
  (doseq [n [70 500]]
    (let [s (init-pick (nd/powerset (nd/interval 1 n)))]
      (is (set? s))
      (is (every? #(<= 1 % n) s)))))

(deftest int-pick-can-be-negative
  ;; picker_tests.rs int_pick_can_be_negative: over seeds 0..99 Int gives both signs
  (let [xs (map #(init-pick 'Int %) (range 100))]
    (is (some neg? xs))
    (is (some pos? xs))))

(deftest nat-pick-is-non-negative
  ;; picker_tests.rs nat_pick_is_non_negative
  (is (every? #(not (neg? (init-pick 'Nat %))) (range 100))))

(deftest one-of-retries
  (testing "nondet.rs: a small set is retried position by position until the body holds"
    (let [r (nd/rng 7), tried (atom [])]
      (is (= :ok (nd/one-of r (nd/interval 1 10)
                            (fn [v] (swap! tried conj v) (if (= v 4) :ok false)))))
      (is (= 4 (last @tried)))
      (is (= (count @tried) (count (distinct @tried))))))
  (testing "every value tried and none enabled: false, and exhausted"
    (let [ex (atom nil)]
      (is (false? (nd/one-of (nd/rng 1) #{1 2 3} (constantly false) ex)))
      (is (true? @ex))))
  (testing "simulator_tests.rs one_of_empty_set_ok: oneOf on the empty set disables the action"
    (let [ex (atom nil)]
      (is (false? (nd/one-of (nd/rng 1) #{} (fn [_] (throw (ex-info "never run" {}))) ex)))
      (is (true? @ex))))
  (testing "a set past the threshold is picked once, not retried"
    (let [ex (atom nil), n (atom 0)]
      (is (false? (nd/one-of (nd/rng 1) (nd/interval 1 1000) (fn [_] (swap! n inc) false) ex)))
      (is (= 1 @n))
      (is (false? @ex)))))

(deftest any-takes-an-enabled-action
  (testing "builtins.rs actionAny: the first enabled of a shuffled order"
    (is (= :b (nd/action-any (nd/rng 3) [(constantly false) (constantly :b) (constantly false)])))
    (is (false? (nd/action-any (nd/rng 3) [(constantly false) (constantly false)])))
    (is (false? (nd/action-any (nd/rng 3) []))))
  (testing "over seeds, every enabled action is taken by some"
    (is (= #{:a :b} (set (for [s (range 40)]
                           (nd/action-any (nd/rng s) [(constantly :a) (constantly false) (constantly :b)])))))))

(deftest a-seed-replays
  (is (= (repeatedly 5 #(nd/next! (nd/rng 9) 1000)) (repeatedly 5 #(nd/next! (nd/rng 9) 1000))))
  (let [r (nd/rng 9) xs (doall (repeatedly 5 #(nd/next! r 1000)))]
    (is (< 1 (count (distinct xs))))))

(deftest stateful-any
  ;; stateful_tests.rs action_any_test, state 123456: init = any { x' = 1, x' = 2 },
  ;; step = any { x' = x * 3, x' = x * 4 }, read 2, 8, 32
  (let [r (nd/rng 123456)
        x0 (nd/action-any r [(constantly 1) (constantly 2)])
        x1 (nd/action-any r [#(* x0 3) #(* x0 4)])
        x2 (nd/action-any r [#(* x1 3) #(* x1 4)])]
    (is (= [2 8 32] [x0 x1 x2]))))
