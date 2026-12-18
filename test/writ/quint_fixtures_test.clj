(ns writ.quint-fixtures-test
  "quint's testFixture/veil value fixtures and the larger instances of examples/classic
  (Apache-2.0, Copyright 2022 Informal Systems).  The large instances run only with
  WRIT_SLOW=1; their times on an M-series laptop are in each test."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.quint-values-spec]))

(when (= "1" (System/getenv "WRIT_SLOW"))
  (require 'writ.spec-demo.bakery-wide-spec 'writ.spec-demo.lamport-mutex-3-spec
           'writ.spec-demo.readers-writers-5-spec 'writ.spec-demo.two-layered-cache-spec))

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

(deftest bakery-at-domain-0..2
  ;; quint's examples dashboard verifies Bakery's correctness; at N = 2, tickets 0..2, writ
  ;; explores every reachable state (1863, 3 s).  With :kernel every law of its certificate is
  ;; kernel-checked, init:ready among them now that the kernel models its init's into/for and
  ;; zipmap over `processes` (writ-c7d.43), so the verdict is :proved (980 s, 53M heartbeats
  ;; over the laws).  No :entry no longer caps it (writ-c7d.27)
  (when (slow?)
    (let [r (spec/check 'writ.spec-demo.bakery-wide-spec {:seed 1 :adequacy false :kernel {}})
          c (inv r 'correctness)]
      (is (= 1863 (get-in r [:model-check :states])))
      (is (= :explored-all-reachable-states (get-in r [:model-check :termination :kind])))
      (is (= :proved (:verdict c)))
      (is (= :kernel-checked (get-in c [:kernel :status])) (pr-str (:kernel c))))))

(deftest lamport-mutex-3-10
  ;; quint verifies Mutex at LamportMutex_3_10 to Apalache's --max-steps 10, no violation;
  ;; writ searches the 18650 states of those runs (35 s, 3.3 GB) and finds none either
  (when (slow?)
    (let [r (check 'writ.spec-demo.lamport-mutex-3-spec)
          s (inv r 'mutex)]
      (is (= 18650 (get-in r [:model-check :states])))
      (is (= :inconclusive (:verdict s)))
      (is (= :reached-depth-bound (get-in r [:model-check :termination :kind]))))))

(deftest readers-writers-5
  ;; quint verifies TypeOK and Safety at ReadersWriters_5; writ's explicit search finds no
  ;; violation in the states it can hold (20000, 15 s), and says inconclusive
  (when (slow?)
    (let [r (check 'writ.spec-demo.readers-writers-5-spec)]
      (is (not-any? #(= :violated (:verdict %)) (:invariants r)))
      (is (every? #(= :inconclusive (:verdict %)) (:invariants r))))))

(deftest two-layered-cache-every-state
  ;; TLC's check (check_with_tlc.sh --invariant readAfterWrite,writeAfterWrite): writ
  ;; explores all 98288 reachable states (80 s) and both hold
  (when (slow?)
    (let [s 'writ.spec-demo.two-layered-cache-spec
          e (get @spec/registry s)
          r (try (swap! spec/registry assoc-in [s :behaviour-model-checks] [{:max-states 100000}])
                 (check s)
                 (finally (swap! spec/registry assoc s e)))]
      (is (= 98288 (get-in r [:model-check :states])))
      (is (= :explored-all-reachable-states (get-in r [:model-check :termination :kind])))
      (is (every? #(#{:tested :proved} (:verdict %)) (:invariants r))))))
