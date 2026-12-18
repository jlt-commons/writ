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

(defn- rand64-ref
  "squares_rnd::rand64 as it was first written here, on unbounded integers mod 2^64."
  [counter key]
  (let [u32 4294967296, u64 18446744073709551616
        wrap #(mod % u64)
        swap-halves #(+' (quot % u32) (wrap (*' (mod % u32) u32)))
        xor64 (fn [a b] (+' (*' (bit-xor (long (quot a u32)) (long (quot b u32))) u32)
                            (bit-xor (long (mod a u32)) (long (mod b u32)))))
        x (wrap (*' counter key)) y x z (wrap (+' y key))
        x (swap-halves (wrap (+' (*' x x) y)))
        x (swap-halves (wrap (+' (*' x x) z)))
        x (swap-halves (wrap (+' (*' x x) y)))
        t (wrap (+' (*' x x) z))
        x (swap-halves t)]
    (xor64 t (quot (wrap (+' (*' x x) y)) u32))))

(deftest rand64-on-machine-words-draws-as-before
  ;; rand64 on 64-bit words (wrapping arithmetic) gives what it gave on big integers, so a
  ;; seed draws what quint draws
  (doseq [c (concat (range 200) [0x42 123456 2147483647 9223372036854775807 9223372036854775808
                                  18446744073709551614 18446744073709551615]
                    (map #(* % 7919 104729) (range 1 200)))]
    (is (= (rand64-ref c nd/squares-key) (nd/rand64 c nd/squares-key)) (str c)))
  (doseq [b [1 2 3 7 1000 4294967296 9223372036854775807 9223372036854775808 18446744073709551615]
          s (concat [0x42] (range 20))]
    ;; next! draws rand64(key, counter), the crate's argument order
    (is (= (mod (rand64-ref nd/squares-key s) b) (nd/next! (nd/rng s) b)) (str b " " s))
    (is (= (rand64-ref s nd/squares-key) (nd/rand64 s nd/squares-key)))))

(deftest items-of-numbers-in-order-are-themselves
  ;; a range a draw is made from is sorted and distinct already: it is not sorted again
  (is (= [0 1 2 3] (nd/items (range 4))))
  (is (= [1 2 3] (nd/items [3 1 2 2])))
  (is (= [1 2 5] (nd/items '(1 2 5))))
  (is (= [:a :b] (nd/items [:b :a])))
  (is (= (init-pick #{3 2 1 0}) (init-pick (range 4)))))

(deftest member-of-a-symbolic-set-is-read-off-its-form
  ;; a run checked its event's parameters by walking the set's items: 2000 in a map over
  ;; 0..MAX_UINT took the life of the process
  (let [max-uint (dec (reduce *' (repeat 256 2)))
        amounts (nd/interval 0 max-uint)]
    (is (true? (nd/member? amounts max-uint)))
    (is (false? (nd/member? amounts (inc max-uint))))
    (is (false? (nd/member? amounts 1.5)))
    (is (true? (nd/member? (nd/maps-of (nd/interval 0 3) amounts) {0 2000 1 0 2 0 3 0})))
    (is (false? (nd/member? (nd/maps-of (nd/interval 0 3) amounts) {0 2000 1 0 2 0})))
    (is (false? (nd/member? (nd/maps-of (nd/interval 0 3) amounts) {0 -1 1 0 2 0 3 0})))
    (is (true? (nd/member? (nd/cross #{:a :b} amounts) [:a 7])))
    (is (false? (nd/member? (nd/cross #{:a :b} amounts) [:c 7])))
    (is (false? (nd/member? (nd/cross #{:a :b} amounts) [:a 7 8])))
    (is (true? (nd/member? (nd/powerset (nd/interval 1 100)) #{3 99})))
    (is (false? (nd/member? (nd/powerset (nd/interval 1 100)) #{0})))
    (is (true? (nd/member? 'Nat 5)))
    (is (false? (nd/member? 'Nat -5)))
    (is (true? (nd/member? 'Int -5)))
    (is (true? (nd/member? #{1 2} 2)))
    (is (false? (nd/member? #{1 2} 3)))
    (is (true? (nd/member? [[1 2] [3]] [3])))))
