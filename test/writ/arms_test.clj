(ns writ.arms-test
  "Case arms no input reaches: one for a constructor no ann of the fn
  lets in, beside a default, and a default where every constructor has
  its own arm."
  (:require [clojure.test :refer [deftest is]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(deftest an-arm-no-ann-lets-in-fails
  (let [r (spec/check 'writ.spec-demo.light-arms-spec {:seed 42})]
    (is (not (:ok r)))
    (is (str/includes? (str (:static r)) "the arm for :Amber is never taken") (:message r))))

(deftest a-default-every-constructor-has-an-arm-for-fails
  (let [r (spec/check 'writ.spec-demo.light-default-spec {:seed 42})]
    (is (not (:ok r)))
    (is (str/includes? (str (:static r)) "its default is never taken") (:message r))))

(deftest a-narrowed-step-keeps-its-default
  ;; the door's open-door has a :Shut arm and a default for the Opened
  ;; door no ann lets in: the default is what the coverage rule asks for
  (let [r (spec/check 'writ.spec-demo.door-spec {:seed 42})]
    (is (:ok r) (:message r))))
