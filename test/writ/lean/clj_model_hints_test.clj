(ns writ.lean.clj-model-hints-test
  "writ's own proof of a law seeding the kernel's script (writ.lean.clj-model.hints,
  writ-x9d.3): a fold writ proved by generalising its accumulator is argued by its invariant."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.hints :as hints]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.kernel-laws]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-laws)
(def ^:private total 'writ.spec-demo.kernel-laws/total)

(def ^:private by-acc
  "writ's summary of its proof of total-is-not-negative."
  "by induction on xs, generalising the accumulator of (reduce + 0 xs)")

(defn- law [nm prop & [proof]]
  (cond-> {:law nm :status :proved :prop prop} proof (assoc :proof proof)))

(defn- kernel [rs] (mapv :kernel (:results (kl/check-laws K rs {} {}))))

(deftest a-proof-summary-gives-hints
  (is (= {:induction "xs" :accumulator true} (hints/trace-hints by-acc)))
  (is (= {:induction "xs"} (hints/trace-hints "by induction on xs, splitting on (<= x xs-h)")))
  (is (nil? (hints/trace-hints "by symbolic evaluation, with the solver")))
  (is (nil? (hints/trace-hints nil))))

(deftest a-fold-writ-proved-by-its-accumulator-is-kernel-checked
  (let [nonneg (list 'forall '[xs (List Nat)] (list '<= 0 (list total 'xs)))
        returns (list 'forall '[xs (List Nat)] (list 'or (list total 'xs) true))]
    (testing "without the hint the default script cannot argue the fold"
      (is (= [[:not-checked :script-failed] [:not-checked :script-failed]]
             (map (juxt :status :reason) (kernel [(law 'nonneg nonneg) (law 'returns returns)])))))
    (testing "with it the fold's invariant is the law's own"
      (is (= [:kernel-checked :kernel-checked]
             (map :status (kernel [(law 'nonneg nonneg by-acc) (law 'returns returns by-acc)])))))
    (testing "a hint is only a script: a false law it is given is not checked"
      (let [false-law (list 'forall '[xs (List Nat)] (list '<= 1 (list total 'xs)))]
        (is (= [[:not-checked :script-failed]]
               (map (juxt :status :reason) (kernel [(law 'positive false-law by-acc)]))))))))
