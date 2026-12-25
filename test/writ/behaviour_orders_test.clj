(ns writ.behaviour-orders-test
  "Temporal patterns over steps run at once past the counts writ once
  spelled out order by order (512 orders, an `any` of 4 steps): a walked
  run is read on every order, and a composed law shares the orders, so
  it may still be proved (writ-s87.23)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]
            [writ.spec.temporal :as t]
            [writ.trace :as trace]))

(defn- branch
  "The positions of a branch running steps ss, each giving :ok."
  [ss]
  (vec (mapcat (fn [s] [{:kind :step :step s :v 1} {:kind :outcome :step s :outcome :ok :v 1}]) ss)))

(def ^:private wide
  ;; two branches of 6 positions each: 924 orders
  {:trace [{:kind :step :step 'start :v 1} {:kind :outcome :step 'start :outcome :ok :v 1}
           {:par [(branch '[a1 a2 a3]) (branch '[b1 b2 b3])]}
           {:kind :end :out :done :v 1}]
   :end [:done 1]})

(def ^:private any-pred (fn [_ _] true))

(deftest a-walk-is-read-on-every-order
  (let [p (t/parse '(before a1 b3))]
    (testing "the only orders that break it, every b before a1, are past the first 512"
      ;; interleavings, for showing, lists at most 512 of the 924
      (is (= 512 (count (t/interleavings (:trace wide)))))
      (is (not-any? #(= :violated (t/run-verdict p % any-pred true)) (take 512 (t/interleavings (:trace wide))))))
    (testing "so a walk reads every order, and one breaks it"
      (is (= :violated (t/walk-verdict p wide any-pred)))
      (let [o (t/breaking-order p wide any-pred)]
        (is (= :violated (t/run-verdict p o any-pred true)))
        (is (< (.indexOf (mapv :step o) 'b3) (.indexOf (mapv :step o) 'a1)))))
    (testing "and what every order keeps holds"
      (is (= :holds (t/walk-verdict (t/parse '(before start b3)) wide any-pred)))
      (is (nil? (t/breaking-order (t/parse '(before start b3)) wide any-pred))))
    (testing "a run cut short is decided only where every way on agrees"
      (is (= :inconclusive (t/walk-verdict (t/parse '(once :done)) {:trace (pop (:trace wide))} any-pred))))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- composed? [s nm]
  (let [l (first (filter #(= nm (:name %)) (bh/behaviour-laws s (get @spec/registry s))))]
    (and l (nil? (:walked l)))))

(deftest a-law-over-more-orders-than-it-spells-out
  (testing "three branches of two steps, 34650 orders: composed, and proved"
    (require 'writ.spec-demo.fan-out-spec)
    (let [s 'writ.spec-demo.fan-out-spec
          r (spec/check s {:seed 42 :adequacy false :prove true})]
      (is (:ok r) (:message r))
      (is (composed? s 'fan-out#never))
      (is (= :proved (:status (law r 'fan-out#never))) (:message r))))
  (testing "a false pattern of the same shape is refused, with the order that breaks it"
    (require 'writ.spec-demo.fan-out-broken-spec)
    (let [s 'writ.spec-demo.fan-out-broken-spec
          r (spec/check s {:seed 42 :adequacy false :prove true})]
      (is (not (:ok r)))
      (is (composed? s 'fan-out#never))
      (is (= :failed (:status (law r 'fan-out#never))))
      (is (re-find #"start :ok -> a1 :ok -> a2 :ok .* c2 :ok .*\(one order the steps run at once may take\)" (trace/show (:run (law r 'fan-out#never))))))))

(deftest a-law-over-a-race-of-more-than-four
  (testing "an `any` of five steps: composed, and proved"
    (require 'writ.spec-demo.race5-spec)
    (let [s 'writ.spec-demo.race5-spec
          r (spec/check s {:seed 42 :adequacy false :prove true})]
      (is (:ok r) (:message r))
      (is (composed? s 'race5#never))
      (is (= :proved (:status (law r 'race5#never))) (:message r))))
  (testing "a false pattern of the same shape is refused"
    (require 'writ.spec-demo.race5-broken-spec)
    (let [s 'writ.spec-demo.race5-broken-spec
          r (spec/check s {:seed 42 :adequacy false :prove true})]
      (is (not (:ok r)))
      (is (composed? s 'race5#never))
      (is (= :failed (:status (law r 'race5#never))))
      (is (re-find #"m1 starts .* m5 starts" (trace/show (:run (law r 'race5#never))))))))
