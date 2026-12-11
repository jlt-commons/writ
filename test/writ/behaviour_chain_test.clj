(ns writ.behaviour-chain-test
  "A driver that routes what a call of a chain gives back: by the
  predicates of a step the chain ends in, and where two steps of the
  chain share an outcome tag."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour :as bh]))

(defn- entry [spec-ns] (require spec-ns) (get @spec/registry spec-ns))

(defn- law-of [spec-ns nm]
  (first (filter #(= nm (:name %)) (bh/behaviour-laws spec-ns (entry spec-ns)))))

(defn- law [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- check [spec-ns] (spec/check spec-ns {:seed 42 :adequacy false}))

(defn- mentions? [form x] (boolean (some #(= x %) (tree-seq coll? seq form))))

(deftest a-predicate-test-on-a-chains-call-routes
  (let [r (check 'writ.spec-demo.ticket-link-spec)]
    (is (:ok r) (:message r))
    (is (not (str/includes? (:message r) "not the outcome value")) (:message r)))
  (testing "the call's run ends tagged by reserve, or in a pay outcome by its predicate"
    (let [p (:prop (law-of 'writ.spec-demo.ticket-link-spec 'ticket-link:reserve))]
      (is (mentions? p '(contains? out :receipt)))
      (is (mentions? p '(contains? out :owed))))))

(deftest a-shared-tag-is-told-apart-by-whose-code-gives-it
  (testing "the route law of each step is of its own :short"
    (let [p (:prop (law-of 'writ.spec-demo.ticket-twin-spec 'ticket-twin:pay#route))]
      (is (mentions? p 'not))
      (is (mentions? p '<=))))
  (let [r (check 'writ.spec-demo.ticket-twin-spec)]
    (is (:ok r) (:message r))
    (is (= :tested (:status (law r 'ticket-twin:reserve#route))) (:message r))
    (is (= :tested (:status (law r 'ticket-twin:pay#route))) (:message r))
    (testing "an edge a chained step takes by a path that tests no fn is not vacuous"
      (is (not (str/includes? (:message r) "vacuous")) (:message r))))
  (testing "a driver that sends each step's own :short where the graph does not fails both laws"
    (let [r (check 'writ.spec-demo.ticket-twin-slip-spec)]
      (is (not (:ok r)))
      (is (= :failed (:status (law r 'ticket-twin:reserve#route))) (:message r))
      (is (= :failed (:status (law r 'ticket-twin:pay#route))) (:message r))
      (testing "reserve's by an order that offers nothing, pay's by one that offers too little"
        (is (str/includes? (:message r) "sends reserve's result to :empty") (:message r))
        (is (str/includes? (:message r) "sends pay's result to :refused") (:message r))))))
