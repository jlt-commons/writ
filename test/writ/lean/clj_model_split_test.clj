(ns writ.lean.clj-model-split-test
  "A `… = true` statement proved by kernel reduction, cased where a decision on a free
  parameter is stuck. The kernel checks every proof; a false branch is no proof."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.split :as split]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]))

(use-fixtures :once core-support/isolated-session)

(defn- admit! [nm pairs stmt]
  (kl/ensure-session!)
  (let [goal (:type-ansatz (a/elab-signature (a/env) pairs stmt))
        p (split/proof (a/env) goal)]
    (swap! state/lean-env env/check-constant (env/mk-thm (name/from-string nm) [] goal p))
    true))

(defn- dec= [n x] (list 'Decidable.decide (list '= 'Int (list 'Int.ofNat n) x)))

(deftest a-stuck-decision-is-cased
  (is (admit! "split_test.em" '[[x Int]]
              (list '= 'Bool (list 'Bool.or (dec= 0 'x) (list 'Bool.not (dec= 0 'x))) true))))

(deftest a-decision-taken-above-is-rewritten-below
  ;; x and y are each tested twice: the second test reads the branch the first took
  (is (admit! "split_test.twice" '[[x Int] [y Int]]
              (list '= 'Bool (list 'Bool.or (list 'Bool.and (dec= 1 'x) (dec= 1 'y))
                                   (list 'Bool.or (list 'Bool.not (dec= 1 'x)) (list 'Bool.not (dec= 1 'y))))
                    true))))

(deftest a-false-branch-is-no-proof
  (testing "0 = x is not true of every x"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"reduces to false"
                          (admit! "split_test.false" '[[x Int]] (list '= 'Bool (dec= 0 'x) true))))))
