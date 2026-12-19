(ns writ.unbounded-draws-test
  "An event that draws a parameter from Int or Nat, or from an interval whose bounds are
  terms of the state, is a transition of an inductive invariant: its obligation ranges
  over every integer as one more input of the law, those outside the interval left out."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.int-counter-bad-spec]
            [writ.spec-demo.int-counter-interval-bad-spec]
            [writ.spec-demo.int-counter-interval-spec]
            [writ.spec-demo.int-counter-nat-spec]
            [writ.spec-demo.int-counter-spec]
            [writ.spec-demo.int-counter-uint-bad-spec]
            [writ.spec-demo.int-counter-uint-spec]
            [writ.spec-demo.int-counter-wide-bad-spec]
            [writ.spec-demo.int-counter-wide-spec]
            [writ.spec.behaviour-env :as benv]))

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

(deftest a-parameter-from-an-interval-the-state-bounds
  ;; writ-c7d.139: (fn [s] (interval lo hi)), an integer between two terms of the state
  (let [r (check 'writ.spec-demo.int-counter-interval-spec)]
    (is (= :proved (:verdict (inv r))) (pr-str (inv r)))
    (is (= :proved (:status (add-law r))) (pr-str (add-law r)))))

(deftest an-interval-the-state-bounds-that-breaks-the-invariant
  (let [r (check 'writ.spec-demo.int-counter-interval-bad-spec)]
    (is (not (contains? #{:proved :tested} (:verdict (inv r)))) (pr-str (inv r)))
    (is (= :failed (:status (add-law r))) (pr-str (add-law r)))))

(deftest a-parameter-from-a-huge-constant-interval
  (let [r (check 'writ.spec-demo.int-counter-uint-spec)]
    (is (= :proved (:verdict (inv r))) (pr-str (inv r))))
  (let [r (check 'writ.spec-demo.int-counter-uint-bad-spec)]
    (is (not (contains? #{:proved :tested} (:verdict (inv r)))) (pr-str (inv r)))
    (is (= :failed (:status (add-law r))) (pr-str (add-law r)))))

(deftest an-obligation-binds-an-interval-past-a-few-items
  ;; writ-c7d.140: ERC20's amounts from 0 to 100 were 101 cases of every obligation, and
  ;; the prover spent minutes on them; past obligation-literal-items the amount is an Int
  ;; between the bounds, as for an interval too large to write out
  (let [tr {:kind :env :with '[[k (nd/interval 0 100)] [j (nd/interval 0 3)]]}
        [[_ k] [_ j]] (:with (benv/resolved-sets 'writ.spec-demo.int-counter-wide-spec tr benv/obligation-literal-items))]
    (is (= '(writ.spec.nondet/interval 0 100) k))
    (is (= ''[0 1 2 3] j)))
  (let [tr {:kind :env :with '[[k (nd/interval 0 100)]]}
        [[_ k]] (:with (benv/resolved-sets 'writ.spec-demo.int-counter-wide-spec tr))]
    (is (= (list 'quote (vec (range 101))) k) "the model checker's obligations still write it out")))

(deftest a-parameter-from-a-wide-constant-interval
  (let [r (check 'writ.spec-demo.int-counter-wide-spec)]
    (is (= :proved (:verdict (inv r))) (pr-str (inv r))))
  (let [r (check 'writ.spec-demo.int-counter-wide-bad-spec)]
    (is (not (contains? #{:proved :tested} (:verdict (inv r)))) (pr-str (inv r)))
    (is (= :failed (:status (add-law r))) (pr-str (add-law r)))))
