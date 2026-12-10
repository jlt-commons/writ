(ns writ.pattern-test
  (:require [clojure.test :refer [deftest is]]
            [writ.pattern :as p]))

(def ^:private qvar? #(and (symbol? %) (= \? (first (name %)))))

(defn- vmatch [pat x] (p/match qvar? (fn [a b] (and (vector? a) (vector? b))) pat x {}))

(deftest bind-is-consistent
  (is (= '{?x 1} (p/bind {} '?x 1)))
  (is (= '{?x 1} (p/bind '{?x 1} '?x 1)))
  (is (nil? (p/bind '{?x 1} '?x 2)))
  (is (nil? (p/bind nil '?x 1))))

(deftest match-binds-variables-where-they-stand
  (is (= '{?a 1 ?b [2 3]} (vmatch '[:f ?a ?b] [:f 1 [2 3]])))
  (is (= '{?a 1} (vmatch '[?a [?a]] [1 [1]])))
  (is (nil? (vmatch '[?a [?a]] [1 [2]])))
  (is (nil? (vmatch '[:f ?a] [:g 1])))
  (is (nil? (vmatch '[:f ?a] [:f 1 2])))
  (is (= {} (vmatch :k :k))))

(deftest match-parts-needs-equal-counts
  (let [step (fn [p x m] (when (= p x) m))]
    (is (= {} (p/match-parts step [1 2] [1 2] {})))
    (is (nil? (p/match-parts step [1 2] [1] {})))
    (is (nil? (p/match-parts step [1 2] [1 3] {})))))
