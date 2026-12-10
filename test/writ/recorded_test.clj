(ns writ.recorded-test
  "Calls recorded from real use, checked against the spec: each must be
  of a signed fn, fit its ann and contracts, agree with its fails forms,
  and still give the result it gave."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]
            [writ.spec-demo.outcomes]
            [writ.spec-demo.outcomes-spec]))

(deftest recorded-calls-the-spec-accounts-for-pass
  (let [r (spec/check 'writ.spec-demo.outcomes-recorded-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= 3 (count (:recorded r))))))

(deftest recorded-calls-it-does-not-fail
  (let [r (spec/check 'writ.spec-demo.outcomes-drift-spec {:seed 42})
        m (:message r)]
    (is (not (:ok r)))
    (testing "a result the code no longer gives"
      (is (str/includes? m "recorded (withdraw 100 30 false) returned [:Ok 80], but `withdraw` now returns [:Ok 70]") m))
    (testing "arguments the ann does not let in"
      (is (str/includes? m "recorded (withdraw -5 1 false):") m))
    (testing "a result its fails forms do not allow"
      (is (str/includes? m "recorded (withdraw 5 1 true) returned [:Insufficient], but (fails withdraw :Frozen ...) holds of its arguments") m))
    (testing "a fn the spec does not sign"
      (is (str/includes? m "recorded (deposit 1 2) is of `deposit`, which the spec does not sign") m))))

(deftest record-logs-the-outermost-signed-calls
  (let [path (str (java.io.File/createTempFile "writ-rec" ".edn"))
        _ (spit path "[]")
        out (spec/record 'writ.spec-demo.outcomes-spec path
                         #(writ.spec-demo.outcomes/withdraw 10 3 false))]
    (is (= [:Ok 7] out))
    (is (= '[{:fn withdraw :args [10 3 false] :result [:Ok 7]}] (edn/read-string (slurp path))))))
