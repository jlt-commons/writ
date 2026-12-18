(ns writ.unbounded-draws-test
  "An event that draws a parameter from Int or Nat is a transition of an inductive
  invariant: its obligation ranges over every integer as one more input of the law."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.int-counter-bad-spec]
            [writ.spec-demo.int-counter-nat-spec]
            [writ.spec-demo.int-counter-spec]))

(defn- check [spec-ns] (spec/check spec-ns {:seed 1 :adequacy false :cache false :more-trials false}))

(defn- inv [r] (first (filter #(= 'non-negative (:invariant %)) (:invariants r))))

(defn- add-law [r] (first (filter #(str/ends-with? (str (:law %)) "non-negative:wait:add") (:laws r))))

(deftest a-nat-parameter-is-an-input-of-the-obligation
  ;; not :ok: the target's can-add?, the Int spec's guard, is a public fn this spec leaves
  ;; unsigned
  (let [r (check 'writ.spec-demo.int-counter-nat-spec)]
    (is (= :proved (:verdict (inv r))) (pr-str (inv r)))
    (is (= :proved (:status (add-law r))) (pr-str (add-law r)))))

(deftest an-int-parameter-under-a-guard
  (let [r (check 'writ.spec-demo.int-counter-spec)]
    (is (:ok r) (:message r))
    (is (= :proved (:verdict (inv r))) (pr-str (inv r)))))

(deftest an-int-parameter-that-breaks-the-invariant
  (testing "adding any Int, the count goes negative: the obligation fails, never proved"
    (let [r (check 'writ.spec-demo.int-counter-bad-spec)]
      (is (not (:ok r)))
      (is (not (contains? #{:proved :tested} (:verdict (inv r)))) (pr-str (inv r)))
      (is (= :failed (:status (add-law r))) (pr-str (add-law r))))))
