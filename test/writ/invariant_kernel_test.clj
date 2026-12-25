(ns writ.invariant-kernel-test
  "An invariant the kernel checks whole: its composition (writ.lean.reachable) and every
  obligation law it rests on. And the other way: an obligation the trials refute is
  refused by the kernel too, when it is made to try."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.lean.clj-model.laws :as kl]
            [writ.spec-demo.inv-tick-spec]
            [writ.spec-demo.inv-tick-destructured-spec]
            [writ.spec-demo.inv-tick-weak-spec]
            [writ.spec-demo.inv-tick-broken-spec]))

(defn- summary [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- kernel-of [r law] (:kernel (first (filter #(= law (:law %)) (:laws r)))))

(deftest inv-tick-is-kernel-checked-whole
  ;; the obligations over the vars: even? and mod of the total, its update by the step
  (let [r (spec/check 'writ.spec-demo.inv-tick-spec {:seed 42 :adequacy false :kernel {}})]
    (is (:ok r))
    (doseq [inv '[even-total counting never-three]]
      (testing (str inv)
        (let [s (summary r inv)]
          (is (= :kernel-checked (get-in s [:kernel :status])) (pr-str (:kernel s)))
          (is (every? #(= :kernel-checked (:kernel %)) (:obligations s)) (pr-str (:obligations s))))))))

(defn- forced
  "spec/check of s with the kernel made to attempt every law, the failed ones among them."
  [s]
  (let [check-laws kl/check-laws]
    ;; the failed ones taken to the kernel as if tested, then given their status back
    (with-redefs [kl/check-laws (fn [ns rs tenv opts]
                                  (update (check-laws ns (mapv #(cond-> % (= :failed (:status %)) (assoc :status :tested)) rs)
                                                      tenv opts)
                                          :results #(mapv (fn [r0 r] (assoc r :status (:status r0))) rs %)))]
      (spec/check s {:seed 42 :adequacy false :cache false :kernel {}}))))

(deftest the-kernel-refuses-what-the-trials-refute
  (testing "never-three alone is not inductive: tick:more is not kernel-checked"
    (let [r (forced 'writ.spec-demo.inv-tick-weak-spec)]
      (is (false? (:ok r)))
      (is (not= :kernel-checked (:status (kernel-of r 'inv-tick#invariant:never-three:tick:more))))
      (is (not= :kernel-checked (get-in (summary r 'never-three) [:kernel :status])))))
  (testing "small is broken by a run: its step's obligation is not kernel-checked"
    (let [r (forced 'writ.spec-demo.inv-tick-broken-spec)]
      (is (false? (:ok r)))
      (is (not= :kernel-checked (:status (kernel-of r 'inv-tick#invariant:small:tick:more))))
      (is (not= :kernel-checked (get-in (summary r 'small) [:kernel :status]))))))

(deftest a-destructuring-predicate-is-read-and-kernel-checked
  ;; writ-c7d.21: (fn [{:keys [n]}] ..) was refused by step-pred
  (let [r (spec/check 'writ.spec-demo.inv-tick-destructured-spec {:seed 42 :adequacy false :kernel {}})]
    (doseq [inv '[even-total counting]]
      (let [s (summary r inv)]
        (is (= :proved (:verdict s)) (pr-str s))
        (is (= :kernel-checked (get-in s [:kernel :status])) (pr-str (:kernel s)))))
    (testing "and one that is false is still refused"
      (is (false? (:ok r)))
      (is (contains? #{:not-inductive :violated} (:verdict (summary r 'positive))))
      (is (not= :kernel-checked (get-in (summary r 'positive) [:kernel :status]))))))
