(ns writ.test-runner-test
  "The runner's spread processes."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.test-runner :as runner]))

(deftest a-spread-process-gets-a-bounded-stack
  (testing "with no JOLT_STACK_LIMIT, a test process's stack is bounded at 1g, not Jolt's default
            of 80% of the heap ceiling, which a runaway recursion takes minutes and the machine's
            memory to reach (writ-83t)"
    (is (= "1g" (get (#'runner/child-env {"HOME" "/h"}) "JOLT_STACK_LIMIT")))
    (is (= "/h" (get (#'runner/child-env {"HOME" "/h"}) "HOME"))))
  (testing "one that is set is kept"
    (is (= "-1" (get (#'runner/child-env {"JOLT_STACK_LIMIT" "-1"}) "JOLT_STACK_LIMIT")))))
