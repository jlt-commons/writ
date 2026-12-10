(ns writ.lean.clj-model-contract-test
  "The Clojure model contract (writ.lean.clj-model-contract-rows): every row's form is
   translated into the model, the kernel evaluates it on generated EDN, and Jolt runs the same
   form. A model answer that differs from Jolt's fails the row; so do more no-claims than the
   row allows. Ansatz's check that doc/clojure-model-contract.md equals the rendered table is
   left out with the rendering.

  Ported from Ansatz's test/ansatz/clj_model_contract_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model-contract-rows :as contract]
            [writ.lean.clj-model-support :as s]))

(use-fixtures :once s/setup)

(defn- check-group [group]
  (doseq [row contract/rows :when (= group (:group row))]
    (let [result (s/run-model-row row)
          {:keys [ok? why]} (s/model-row-verdict row result)]
      (testing (str (:id row) " " (pr-str (:form row)))
        (is ok? (str (:id row) ": " why))))))

(deftest numbers (check-group :numbers))
(deftest equality (check-group :equality))
(deftest control (check-group :control))
(deftest types (check-group :types))
(deftest collections (check-group :collections))
(deftest sequences (check-group :sequences))
(deftest maps (check-group :maps))
(deftest functions (check-group :functions))
(deftest strings (check-group :strings))
(deftest destructuring (check-group :destructuring))
(deftest recursion (check-group :recursion))

(deftest a-model-without-answers-fails-its-row
  (let [row {:id :probe/none :form '(+ a b) :params '[[a :int] [b :int]] :max-no-claim 0.0}
        result {:counts {:agree 0 :throws 3 :no-claim 40 :model-bug 0}}]
    (is (not (:ok? (s/model-row-verdict row result))))))

(deftest a-model-bug-fails-its-row
  (let [row {:id :probe/bug :form '(+ a b) :params '[[a :int] [b :int]] :max-no-claim 1.0}
        result {:counts {:agree 10 :throws 0 :no-claim 0 :model-bug 1}}]
    (is (not (:ok? (s/model-row-verdict row result))))))

(deftest every-row-is-well-formed
  (doseq [r contract/rows]
    (is (keyword? (:id r)))
    (is (some #{(:group r)} (map first contract/group-titles)) (str (:id r)))
    (is (number? (:max-no-claim r)) (str (:id r)))
    (is (every? (fn [[p k]] (and (symbol? p) (keyword? k))) (:params r)) (str (:id r))))
  (is (apply distinct? (map :id contract/rows)) "row ids are unique")
  (is (<= 150 (count contract/rows))))
