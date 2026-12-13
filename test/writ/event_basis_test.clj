(ns writ.event-basis-test
  "A spec the environment drives (`on` events, no :entry, no code routing its steps) reaches
  :proved, about its model, when its event fns and step code are proved (writ-c7d.27); a
  step that breaks its outcomes, an event law only tested, an event with an effect, or a
  driver in the target leaves it short of :proved."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.event-basis :as event-basis]
            [writ.spec-demo.event-counter-inv-spec]
            [writ.spec-demo.event-counter-rank-spec]
            [writ.spec-demo.event-counter-tested-spec]
            [writ.spec-demo.event-counter-bad-start-spec]
            [writ.spec-demo.event-counter-logged-spec]
            [writ.spec-demo.event-counter-driven-spec]
            [writ.spec-demo.inv-route-run-spec]))

(defn- check [s & [opts]] (spec/check s (merge {:seed 1 :adequacy false} opts)))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- summaries
  "The invariants' summaries of spec s from law results rs."
  [s rs]
  (:summaries (ind/results-with s (get @spec/registry s) rs {})))

(defn- proved-all [r] (mapv #(assoc % :status :proved) (:laws r)))

(def ^:private inv-kernel
  (delay (check 'writ.spec-demo.event-counter-inv-spec {:kernel {:budget-ms 120000}})))

(deftest an-event-driven-invariant-is-proved
  (let [r @inv-kernel
        s (inv r 'bounded)]
    (testing "its obligations proved and the start step's law kernel-checked: proved"
      (is (= :proved (:verdict s)) (:text s))
      (is (= :kernel-checked (get-in s [:kernel :status])))
      (is (empty? (get-in s [:routing :capped]))))
    (testing "the verdict says what it is about"
      (is (= event-basis/about (get-in s [:routing :about])))
      (is (str/includes? (:text s) "environment-driven system")))
    (testing "without the kernel the prover proves the start step's constant law: proved
              (writ-c7d.40)"
      (let [r (check 'writ.spec-demo.event-counter-inv-spec {:cache false})
            s (inv r 'bounded)]
        (is (= :proved (:status (first (filter #(= 'event-counter:start (:law %)) (:laws r))))))
        (is (= :proved (:verdict s)) (:text s))
        (is (empty? (get-in s [:routing :capped])))))
    (testing "the start step's law only tested, and that, not a missing :entry, holds it at
              tested"
      (let [rs (mapv #(cond-> (dissoc % :kernel)
                        (= 'event-counter:start (:law %)) (assoc :status :tested))
                     (:laws r))
            s (first (summaries 'writ.spec-demo.event-counter-inv-spec rs))]
        (is (= :tested (:verdict s)))
        (is (= ["the routing law event-counter:start is tested, not proved"] (get-in s [:routing :capped])))))))

(deftest an-event-driven-rank-is-proved
  (let [r (check 'writ.spec-demo.event-counter-rank-spec {:kernel {:budget-ms 120000}})
        p (first (filter #(= 'reaches-three (:property %)) (:temporals r)))]
    (is (= :proved (:verdict p)) (:text p))
    (is (= :kernel-checked (get-in p [:kernel :status])))
    (is (str/includes? (:text p) "environment-driven system"))))

(deftest a-step-that-breaks-its-outcomes-is-never-proved
  (testing "a first step giving an outcome its graph lacks fails the check"
    (let [r (check 'writ.spec-demo.event-counter-bad-start-spec)]
      (is (false? (:ok r)))
      (is (not-any? #(= :proved (:verdict %)) (:invariants r)))))
  (let [rs (proved-all @inv-kernel)]
    (testing "the start step's law failed: unproved, whatever the obligations"
      (let [s (first (summaries 'writ.spec-demo.event-counter-inv-spec
                                (mapv #(cond-> % (= 'event-counter:start (:law %)) (assoc :status :failed)) rs)))]
        (is (= :unproved (:verdict s)))
        (is (some #(re-find #"event-counter:start is failed" %) (:unstated s)))))
    (testing "the start step with no law: unproved"
      (let [s (first (summaries 'writ.spec-demo.event-counter-inv-spec
                                (vec (remove #(= 'event-counter:start (:law %)) rs))))]
        (is (= :unproved (:verdict s)))
        (is (some #(re-find #"step `start` has no law" %) (:unstated s)))))
    (testing "with everything proved, proved"
      (is (= :proved (:verdict (first (summaries 'writ.spec-demo.event-counter-inv-spec rs))))))))

(deftest an-event-whose-law-is-only-tested-is-not-proved
  (let [r (check 'writ.spec-demo.event-counter-tested-spec)
        step-law 'event-counter#invariant:bounded:system:step
        rs (mapv #(if (= step-law (:law %)) % (assoc % :status :proved)) (:laws r))
        s (first (summaries 'writ.spec-demo.event-counter-tested-spec rs))]
    (is (= :tested (:status (first (filter #(= step-law (:law %)) (:laws r))))))
    (is (= :tested (:verdict s)))))

(deftest an-event-with-an-effect-is-not-proved
  (let [r (check 'writ.spec-demo.event-counter-logged-spec)
        s (inv r 'bounded)]
    (is (= :unproved (:verdict s)))
    (is (some #(re-find #"event :step at `system` does :state" %) (:unstated s)))
    (testing "even with every law proved"
      (is (= :unproved (:verdict (first (summaries 'writ.spec-demo.event-counter-logged-spec (proved-all r)))))))))

(deftest a-driver-in-the-target-is-not-the-environment
  (let [r (check 'writ.spec-demo.event-counter-driven-spec)
        s (inv r 'bounded)]
    (is (= :unproved (:verdict s)))
    (is (some #(re-find #"`main-loop` calls the step `start`, a driver" %) (:unstated s)))
    (is (= :unproved (:verdict (first (summaries 'writ.spec-demo.event-counter-driven-spec (proved-all r))))))))

(deftest a-driver-found-by-its-name-is-held-to-the-vars
  ;; regression: with no :entry the driver writ finds by its name (`run`) was not read for
  ;; updates of the vars outside the steps, and the invariant could be proved
  (let [r (check 'writ.spec-demo.inv-route-run-spec)
        s (first (summaries 'writ.spec-demo.inv-route-run-spec (proved-all r)))]
    (is (= :unproved (:verdict s)))
    (is (some #(re-find #"`run` updates `total` outside the steps" %) (:unstated s)))))

(deftest quint-semaphore-is-kernel-checked
  ;; Veil's semaphore: each invariant's obligations, over a set of processes drawn from
  ;; (Or :p1 :p2 :p3), kernel-checked
  (let [r (check 'writ.spec-demo.semaphore-inv-spec {:kernel {:budget-ms 120000}})]
    (doseq [n '[mutex free-when-empty]]
      (let [s (inv r n)]
        (is (= :proved (:verdict s)) (:text s))
        (is (= :kernel-checked (get-in s [:kernel :status])) (pr-str (:kernel s)))))))

(deftest the-init-law-reads-the-model-states-sets
  ;; writ-c7d.45: the reachable states are sets of maps; the prover holds them as constants
  (require 'writ.spec-demo.two-phase-mc-spec)
  (let [r (check 'writ.spec-demo.two-phase-mc-spec)
        law (first (filter #(= "two-phase#model:consistent:init:ready" (str (:law %))) (:laws r)))]
    (is (= :proved (:status law)) (pr-str (select-keys law [:status :unproved])))))

(deftest quint-two-phase-commit-is-proved
  ;; Veil's two_phase_commit_ok model checked: 289 states, the certificate's laws decided by
  ;; evaluation and kernel-checked with the init step's law (150 s on an M-series laptop)
  (when (= "1" (System/getenv "WRIT_SLOW"))
    (require 'writ.spec-demo.two-phase-mc-spec)
    (let [r (check 'writ.spec-demo.two-phase-mc-spec {:kernel {:budget-ms 120000}})
          s (inv r 'consistent)]
      (is (= :proved (:verdict s)) (:text s))
      (is (= :kernel-checked (get-in s [:kernel :status]))))))
