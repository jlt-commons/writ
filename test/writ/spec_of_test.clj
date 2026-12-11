(ns writ.spec-of-test
  "Which behaviour spec a nested step names: the one in its target's
  -spec namespace and no other, whatever else this process has loaded."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.run :as run]
            [writ.spec.behaviour-graph :as bgraph]))

(defn- load-spec
  "Spec namespace nm holding forms; nm."
  [nm & forms]
  (binding [*ns* *ns*]
    (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'graph]]))
               ~@forms)))
  nm)

(deftest a-stray-spec-is-not-taken-for-the-target's
  (let [t 'writ.spec-of-test.lamp
        before [(bgraph/spec-of t) (bgraph/spec-problem t)]]
    (load-spec 'writ.spec-of-test.stray-spec (list 'spec t '{:in {:n Int} :out [:done]}))
    (testing "loading another spec of the target changes nothing it resolves to"
      (is (nil? (first before)))
      (is (nil? (bgraph/spec-of t))))
    (testing "the refusal names the spec it would not take"
      (is (str/includes? (bgraph/spec-problem t) "writ.spec-of-test.lamp-spec"))
      (is (str/includes? (bgraph/spec-problem t) "writ.spec-of-test.stray-spec")))
    (testing "writ.run refuses with the same words"
      (is (thrown-with-msg? Exception #"writ\.spec-of-test\.stray-spec"
                            (run/run t {} {:n 1}))))))

(deftest two-specs-of-one-target-are-both-named
  (let [t 'writ.spec-of-test.bulb]
    (load-spec 'writ.spec-of-test.bulb-a-spec (list 'spec t '{:in {:n Int} :out [:done]}))
    (load-spec 'writ.spec-of-test.bulb-b-spec (list 'spec t '{:in {:n Int} :out [:done]}))
    (is (nil? (bgraph/spec-of t)))
    (is (re-find #"writ\.spec-of-test\.bulb-a-spec, writ\.spec-of-test\.bulb-b-spec"
                 (bgraph/spec-problem t)))))

(deftest the-target's-own-spec-wins-over-any-other
  (let [t 'writ.spec-of-test.candle]
    (load-spec 'writ.spec-of-test.wax-spec (list 'spec t '{:in {:n Int} :out [:lit]}))
    (load-spec 'writ.spec-of-test.candle-spec (list 'spec t '{:in {:n Int} :out [:done]}))
    (is (= 'writ.spec-of-test.candle-spec (first (bgraph/spec-of t))))
    (is (nil? (bgraph/spec-problem t)))))

(deftest a-target-spec-of-something-else-is-refused
  (load-spec 'writ.spec-of-test.torch-spec '(spec writ.spec-of-test.lantern {:in {:n Int} :out [:done]}))
  (is (nil? (bgraph/spec-of 'writ.spec-of-test.torch)))
  (is (str/includes? (bgraph/spec-problem 'writ.spec-of-test.torch)
                     "writ.spec-of-test.torch-spec is the spec of writ.spec-of-test.lantern")))

(deftest a-spec-that-fails-to-load-says-why
  (is (nil? (bgraph/spec-of 'writ.spec-of-fixture.broken)))
  (is (str/includes? (str (bgraph/spec-problem 'writ.spec-of-fixture.broken))
                     "spec_of_fixture/not_there")))
