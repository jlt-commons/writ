(ns writ.lean.surface.clj-refusals-test
  "Clojure forms the elaborator cannot give clojure.core's meaning are refused
  with a structured reason (writ.lean.surface.ingest/refusal-reasons),
  instead of being dropped, misread or rejected late by the kernel.  `^:lean`
  opts a definition out of Clojure surface mode.  The kernel evaluates in
  place of Ansatz's compiled functions.

  Ported from Ansatz's test/ansatz/surface/clj_refusals_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core-support :as cs :refer [runs-to? evals-to?]]
            [writ.lean.surface.ingest :as ingest]))

(use-fixtures :once cs/isolated-session)

(defn- define! [form]
  (binding [*ns* (the-ns 'writ.lean.surface.clj-refusals-test)]
    (eval form)))

(defn- refusal
  "The refusal ex-data of evaluating `form`, or :accepted."
  [form]
  (try (define! form) :accepted
       (catch Exception t
         (or (some #(let [d (ex-data %)] (when (= :clj/refused (:kind d)) d))
                   (take-while some? (iterate ex-cause t)))
             (throw t)))))

(defn- reason [form] (let [r (refusal form)] (if (map? r) (:reason r) r)))

(deftest every-reason-is-documented
  (doseq [[r text] ingest/refusal-reasons]
    (is (keyword? r))
    (is (seq text))))

(deftest bodies-with-several-forms
  (is (= :multi-form-body (reason '(writ.lean.core/defn ^Nat rf-do [^Nat a] (do 1 a)))))
  (is (= :empty-do (reason '(writ.lean.core/defn ^Nat rf-do0 [^Nat a] (do)))))
  (is (= :multi-form-body (reason '(writ.lean.core/defn ^Nat rf-let [^Nat a] (let [x a] x x)))))
  (is (= :multi-form-body (reason '(writ.lean.core/defn ^Nat rf-loop [^Nat a] (loop [i a] i i)))))
  (testing "an a/defn with several body forms is refused when the macro expands"
    (is (= :multi-form-body (reason '(writ.lean.core/defn ^Nat rf-two [^Nat a] 1 a)))))
  (testing "one form in do is its value"
    (define! '(writ.lean.core/defn ^Nat rf-do1 [^Nat a] (do (+ a a))))
    (is (runs-to? '(rf-do1 3) 6))))

(deftest tests-must-be-bool
  (is (= :non-bool-test (reason '(writ.lean.core/defn ^Nat rf-if [^Nat a] (if a 1 2)))))
  (is (= :non-bool-test (reason '(writ.lean.core/defn ^Nat rf-cond [^Nat a] (cond a 1 :else 2)))))
  (is (= :non-bool-test (reason '(writ.lean.core/defn ^Bool rf-and [^Nat a ^Bool p] (and a p)))))
  (let [d (refusal '(writ.lean.core/defn ^Nat rf-if2 [^{:- (Option Nat)} o] (if o 1 2)))]
    (is (= 'o (:form d)) "the refusal names the offending test")
    (is (string? (:hint d)))))

(deftest nil-branches
  (is (= :nil-at-type (reason '(writ.lean.core/defn ^Nat rf-if1 [^Bool p ^Nat a] (if p a)))))
  (is (= :nil-at-type (reason '(writ.lean.core/defn ^Nat rf-when [^Bool p ^Nat a] (when p a)))))
  (is (= :nil-at-type (reason '(writ.lean.core/defn ^Nat rf-cond0 [^Nat a] (cond (< a 1) 1)))))
  (testing "at a List type the missing branch is the empty list"
    (define! '(writ.lean.core/defn ^{:- (List Nat)} rf-when-list [^Bool p ^{:- (List Nat)} xs] (when p xs)))
    (is (runs-to? '(rf-when-list true [1]) [1]))
    (is (evals-to? '(rf-when-list false [1]) '(List.nil Nat)))))

(deftest arithmetic-arities
  (is (= :nat-negation (reason '(writ.lean.core/defn ^Nat rf-neg [^Nat a] (- a)))))
  (define! '(writ.lean.core/defn ^Nat rf-sum0 [^Nat a] (+ (+) (* a) (*))))
  (is (runs-to? '(rf-sum0 3) 4)))

(deftest comparisons-that-are-not-binary-chain
  (define! '(writ.lean.core/defn ^Bool rf-chain [^Nat a ^Nat b ^Nat c] (< a b c)))
  (is (runs-to? '(rf-chain 1 2 3) 'true))
  (is (runs-to? '(rf-chain 1 3 2) 'false))
  (define! '(writ.lean.core/defn ^Bool rf-one [^Nat a] (= a)))
  (is (runs-to? '(rf-one 3) 'true)))

(deftest equality-with-nil
  (is (= :nil-vs-empty (reason '(writ.lean.core/defn ^Bool rf-nil [^{:- (List Nat)} xs] (= xs nil))))))

(deftest get-and-keyword-defaults
  (define! '(writ.lean.core/structure RfPoint [] (x Nat) (y Nat)))
  (testing "a structure field is always present, so the default is unreachable"
    (define! '(writ.lean.core/defn ^Nat rf-getd [^{:- RfPoint} p] (get p :x 9)))
    (is (runs-to? '(rf-getd (RfPoint.mk 3 4)) 3)))
  (is (= :get-non-keyword (reason '(writ.lean.core/defn ^Nat rf-get [^{:- (List Nat)} xs] (get xs 0)))))
  (is (= :get-default (reason '(writ.lean.core/defn ^Nat rf-kwd [^{:- (Option Nat)} o] (:x o 7))))))

(deftest case-needs-a-default
  (is (= :case-no-default (reason '(writ.lean.core/defn ^Nat rf-case [^Nat a] (case a 0 1 2 3))))))

(deftest lean-opt-out
  (testing "^:lean elaborates the body without Clojure surface mode: a 4-element comparison is
            the typed Prop form again, which is not a Bool"
    (is (= :accepted (refusal '(writ.lean.core/defn ^Bool rf-chain-clj [^Nat a ^Nat b ^Nat c] (< a b c)))))
    (is (thrown? Exception (define! '(writ.lean.core/defn ^:lean ^Bool rf-chain-lean [^Nat a ^Nat b ^Nat c]
                                       (< a b c)))))))

(deftest partial-bodies-are-refused
  (testing "^:partial (a trusted axiom for the runtime) is not supported"
    (is (= :partial (reason '(writ.lean.core/defn ^:lean ^:partial ^Nat rf-partial [^Nat n]
                               (if n 0 (rf-partial n))))))))
