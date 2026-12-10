(ns writ.outcomes-test
  "Outcomes no spec form mentions: a constructor a fn returns that no
  fails, law or ann names."
  (:require [clojure.test :refer [deftest is]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(deftest every-outcome-said-passes
  (let [r (spec/check 'writ.spec-demo.outcomes-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (empty? (:unsaid r)))))

(deftest an-outcome-nothing-names-fails
  (let [r (spec/check 'writ.spec-demo.outcomes-unsaid-spec {:seed 42})]
    (is (not (:ok r)))
    (is (= [{:fn 'withdraw :ctor :Frozen}] (mapv #(select-keys % [:fn :ctor]) (:unsaid r))))
    (is (str/includes? (:message r) "`withdraw` returns :Frozen") (:message r))))

(deftest a-step-ann-into-the-state-says-it
  ;; the door demo's anns step into each constructor's state
  (let [r (spec/check 'writ.spec-demo.door-spec {:seed 42})]
    (is (empty? (:unsaid r)) (:message r))))
