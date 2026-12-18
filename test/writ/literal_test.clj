(ns writ.literal-test
  "Literal types: a keyword, string, number or boolean that is a type of
  one value."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.kind :as kind]
            [writ.spec :as spec]
            [writ.spec.surface :as surface]))

(deftest a-literal-is-a-type
  (is (true? (kind/check-type :open {} #{})))
  (is (true? (kind/check-type '(Or :open :overdrawn) {} #{})))
  (is (true? (kind/check-type '(Or "low" "high" 3 true) {} #{})))
  (is (true? (kind/check-type '{:status :open :fee Nat} {} #{})))
  (is (= :Data (kind/type-kind '(Or :open :overdrawn) {}))))

(deftest a-literal-is-a-binder-type
  (is (= '[[k :open]] (surface/parse-binders '[k :open])))
  (is (= '[[s "low"] [n 3] [b true]] (surface/parse-binders '[s "low", n 3, b true]))))

(deftest a-literal-type-holds-its-value-alone
  (is (spec/conforms? :open :open {}))
  (is (not (spec/conforms? :open :closed {})))
  (is (spec/conforms? '(Or "low" "high") "high" {}))
  (is (not (spec/conforms? '(Or "low" "high") "mid" {})))
  (is (spec/conforms? '{:status :open} {:status :open :fee 3} {}))
  (is (not (spec/conforms? '{:status :open} {:status :closed} {}))))

(deftest a-literal-type-generates-its-values
  (is (= #{:open :overdrawn} (set (spec/sample '(Or :open :overdrawn) {} 40))))
  (is (every? #(= :open (:status %)) (spec/sample '{:status :open :fee Nat} {} 20))))

(deftest a-spec-of-literal-types-holds
  (let [r (spec/check 'writ.spec-demo.acct-lit-spec {:seed 42})]
    (is (:ok r) (:message r))))

(deftest a-misspelled-keyword-fails-the-static-check
  (let [r (spec/check 'writ.spec-demo.acct-lit-typo-spec {:seed 42})]
    (is (not (:ok r)))
    (is (str/includes? (str (:static r)) ":opne is not one of (Or :open :overdrawn)") (:message r))))

(deftest a-record-field-of-the-wrong-literal-fails
  (let [r (spec/check 'writ.spec-demo.acct-lit-field-spec {:seed 42})]
    (is (not (:ok r)))
    (is (str/includes? (str (:static r)) ":clsoed") (:message r))))

(deftest an-int-is-any-integer-a-bignum-too
  ;; Int and Nat are the integers, unbounded as quint's and Lean's are: 2^256 - 1 (quint's
  ;; coin.qnt MAX_UINT) is one, though it is no long
  (let [big (dec (reduce * (repeat 256 2N)))]
    (is (spec/conforms? 'Int big {}))
    (is (spec/conforms? 'Nat big {}))
    (is (spec/conforms? 'Int (- big) {}))
    (is (not (spec/conforms? 'Nat (- big) {})))
    (is (not (spec/conforms? 'Int 1.5 {})))))
