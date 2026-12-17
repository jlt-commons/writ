(ns writ.vars-guards-walks-test
  "writ-c7d.11: a `when` guard over the vars, the vars carried through a walked run, and
  through a step that calls the next in its own code."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec-demo.tollgate-spec]
            [writ.spec-demo.tollgate-free-spec]
            [writ.spec-demo.seat-chain-spec]
            [writ.spec-demo.seat-chain-first-spec]))

(use-fixtures :once core-support/isolated-session)

(defn- check [s] (spec/check s {:seed 1 :adequacy false}))

(defn- statuses [r] (into {} (map (juxt :law :status) (:laws r))))

(deftest walked-laws-read-the-vars
  ;; admit is reached by a coin from outside, so its laws walk the graph from :in; each
  ;; walked step keeps the vars it was entered with and left
  (let [r (check 'writ.spec-demo.tollgate-spec)
        st (statuses r)]
    (is (:ok r) (:message r))
    (is (= :tested (st 'tollgate:admit:at)))
    (is (= :tested (st 'tollgate:admit:through:when)))
    (is (= :tested (st 'tollgate:admit:through:ensures)))
    (is (not (re-find #"does not keep per step" (:message r)))))
  (testing "a walked law over the vars that a run breaks fails"
    (let [r (check 'writ.spec-demo.tollgate-free-spec)]
      (is (not (:ok r)))
      (is (= :failed (get (statuses r) 'tollgate:admit:at))))))

(deftest a-guard-reads-the-vars
  (let [r (check 'writ.spec-demo.seat-chain-spec)
        st (statuses r)]
    (is (:ok r) (:message r))
    (is (= :tested (st 'seat-chain:reserve:held:when)))))

(deftest a-chained-step-hands-on-the-vars-it-was-entered-with
  (testing "pay updates no var itself: its law and issue's over the vars compose"
    (let [st (statuses (check 'writ.spec-demo.seat-chain-spec))]
      (is (= :tested (st 'seat-chain:pay:paid:ensures)))
      (is (= :tested (st 'seat-chain:issue:ensures)))))
  (testing "pay-first updates the takings before it calls issue: noted, not claimed"
    (let [r (check 'writ.spec-demo.seat-chain-first-spec)]
      (is (:ok r) (:message r))
      (is (re-find #"`seat-chain-first:pay-first:paid:ensures` is not checked: `pay-first` updates `takings`" (:message r)))
      (is (re-find #"`seat-chain-first:issue:at` is not checked: `pay-first` updates `takings`" (:message r))))))
