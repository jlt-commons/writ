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

(deftest a-spread-process-gets-ci-s-heap-ceiling
  (testing "with no JOLT_MAX_HEAP, a test process's heap is bounded at 4g, what CI's runners give
            it, not a quarter of a larger machine's memory (writ-c7d.147)"
    (is (= "4g" (get (#'runner/child-env {}) "JOLT_MAX_HEAP"))))
  (testing "one that is set is kept"
    (is (= "8g" (get (#'runner/child-env {"JOLT_MAX_HEAP" "8g"}) "JOLT_MAX_HEAP")))))

(deftest every-task-has-a-time
  (testing "every task that runs in a process of its own has a measured time, so a new or
            resharded namespace can't land at the default and unbalance CI's parts (writ-c7d.150)"
    (let [solo (keep #(when (= 1 (count %)) (first %)) (#'runner/spread-tasks))]
      (is (seq solo))
      (is (empty? (remove @#'runner/seconds solo)))))
  (testing "and every time names a task that still exists"
    (let [tasks (set (keep #(when (= 1 (count %)) (first %)) (#'runner/spread-tasks)))]
      (is (empty? (remove tasks (keys @#'runner/seconds)))))))

(deftest drift-shows-stale-times
  (testing "on a runner twice as fast as the EPYC 7763, a task that took its estimate's share
            passes, and one that took far longer is named"
    (let [est {"a" 1000, "b" 1000, "c" 100}
          {:keys [ratio stale]} (#'runner/drift [[["a"] 500] [["b"] 500] [["c"] 600]]
                                                #(get est (first %)))]
      (is (= 0.5 ratio))
      (is (= [["c"]] (map first stale))))))
