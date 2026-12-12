(ns writ.quint-fixtures-test
  "quint's testFixture/veil value fixtures and the larger instances of examples/classic
  (Apache-2.0, Copyright 2022 Informal Systems).  The large instances run only with
  WRIT_SLOW=1; their times on an M-series laptop are in each test."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.quint-values-spec]))

(defn- slow? [] (= "1" (System/getenv "WRIT_SLOW")))

(defn- check [spec-ns] (spec/check spec-ns {:seed 1 :adequacy false}))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(deftest values-scalars-and-containers
  ;; values_scalars.out, values_containers.out: `small` broken after one step, 2 distinct
  ;; states (writ counts init's position too)
  (let [r (check 'writ.spec-demo.quint-values-spec)
        s (inv r 'small)
        at-system (filter #(and (= 'system (:step %)) (not (:outcome %))) (:states (:trace s)))]
    (is (= :violated (:verdict s)))
    (is (= 3 (get-in r [:model-check :states])))
    (testing "the trace's states, the .out's values as EDN"
      (is (= [{:n -1 :b false :r {:who "a" :n 2} :t [3 "x"] :l [1 2]
               :m {"a" 1} :s #{:pong [:ping 4]} :e [:note {:who "b" :n 5}]}
              {:n 0 :b true :r {:who "a" :n 3} :t [4 "x"] :l [1 2 -1]
               :m {"a" 1 "b" 2} :s #{:pong [:ping 4] [:ping -1]} :e :pong}]
             (mapv :value at-system))))
    (testing "the trace reads back as it was written"
      (is (= (:trace s) (edn/read-string (pr-str (:trace s))))))))
