(ns writ.lean.clj-model-split-test
  "A `… = true` statement proved by reduction, cased where a decision on a free parameter is
  stuck, a branch whose Int decisions contradict each other refuted by omega. The kernel
  checks every proof; a false branch omega cannot refute is no proof."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.split :as split]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.spec-demo.kernel-split]))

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

(deftest a-false-branch-omega-refutes-is-closed
  ;; 0 = x and 1 = x both taken: no x is both
  (is (admit! "split_test.refuted" '[[x Int]]
              (list '= 'Bool (list 'Bool.or (list 'Bool.not (dec= 0 'x)) (list 'Bool.not (dec= 1 'x))) true))))

;; laws over Bool and Int parameters, the script not run: only the split checks them
(def ^:private K 'writ.spec-demo.kernel-split)

(defn- f [s] (symbol (str K) (str s)))

(defn- check-split [law prop]
  (kl/ensure-session!)
  (with-redefs [b/prove-conforms! (fn [& _] (throw (ex-info "no script here" {})))]
    (kl/check-law K law prop {} {})))

(deftest a-law-over-bools-and-ints-is-checked-by-splitting
  (is (= :checked (:kernel (check-split 'bump-grows
                                        (list 'forall '[on Bool n Int]
                                              (list '=> '(< n 1000) (list '<= 'n (list (f 'bump) 'on 'n))))))))
  (testing "a branch the facts rule out is closed by omega"
    (is (= :checked (:kernel (check-split 'tally-bound
                                          (list 'forall '[a Bool b Bool va Int vb Int e Int]
                                                (list '=> (list '<= (list (f 'tally) 'a 'b 'va 'vb) 'e)
                                                      (list '<= (list (f 'tally) 'a 'b 'va 'vb) (list 'inc 'e)))))))))
  (testing "a law false at some value is not"
    (is (not= :checked (:kernel (check-split 'bump-strict
                                             (list 'forall '[on Bool n Int]
                                                   (list '< 'n (list (f 'bump) 'on 'n)))))))
    (is (not= :checked (:kernel (check-split 'tally-one
                                             (list 'forall '[a Bool b Bool va Int vb Int]
                                                   (list '<= (list (f 'tally) 'a 'b 'va 'vb) 1))))))))

(deftest a-string-said-to-be-two-literals-is-refuted
  ;; writ-c7d.57: a branch where a String or keyword parameter equals two literals, or equals
  ;; one and not, is closed by decide on the literals, the script not run
  (doseq [[law prop] [['kw-two '(forall [k Keyword] (if (= k :a) (if (= k :b) false true) true))]
                      ['str-two '(forall [s String] (if (= s "x") (not= s "y") true))]
                      ['str-flip '(forall [s String] (if (= "x" s) (if (= s "x") true false) true))]]]
    (is (= :checked (:kernel (check-split law prop))) (str law)))
  (testing "a law false at some value is not"
    (doseq [[law prop] [['kw-is-b '(forall [k Keyword] (if (= k :a) (= k :b) true))]
                        ['str-is-y '(forall [s String] (if (= s "x") (= s "y") true))]
                        ['two-strs '(forall [s String, t String] (if (= s "x") (if (= t "y") (= s t) true) true))]]]
      (is (not= :checked (:kernel (check-split law prop))) (str law)))))
