(ns writ.quint-conformance-test
  "quint's examples/classic/distributed (Apache-2.0, Copyright 2022 Informal Systems) model
  checked by writ, each verdict as quint's tools give it: Veil's state count where quint
  publishes one (TwoPhaseCommit, 288), else the examples' dashboard, where `quint verify`
  passes the declared invariants (examples/README.md, .scripts/run-example.sh)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.classic-tpc-spec]
            [writ.spec-demo.readers-writers-spec]
            [writ.spec-demo.dining-philosophers-spec]
            [writ.spec-demo.ewd840-spec]
            [writ.spec-demo.bakery-spec]
            [writ.spec-demo.lamport-mutex-spec]))

(defn- check [spec-ns] (spec/check spec-ns {:seed 1 :adequacy false}))

(defn- verdicts [r] (into {} (map (juxt :invariant :verdict) (:invariants r))))

(defn- holds? [v] (contains? #{:proved :tested} v))

(defn- at [g step] (count (filter #(= step (:step %)) (:states g))))

(deftest two-phase-commit
  (let [g (ms/explore 'writ.spec-demo.classic-tpc-spec {})
        r (check 'writ.spec-demo.classic-tpc-spec)]
    (testing "Veil explores 288 states of two_phase_commit_3 (integration-tests/veil.md)"
      (is (= 288 (at g 'system)))
      (is (= :explored-all-reachable-states (get-in g [:termination :kind]))))
    (is (:ok r))
    (is (every? holds? (vals (verdicts r))))
    (is (= '#{consistency agreement} (set (keys (verdicts r)))))))

(deftest readers-writers
  (let [r (check 'writ.spec-demo.readers-writers-spec)]
    (is (:ok r))
    (is (= 391 (get-in r [:model-check :states])))
    (is (every? holds? (vals (verdicts r))))))

(deftest dining-philosophers
  (let [r (check 'writ.spec-demo.dining-philosophers-spec)]
    (is (:ok r))
    (is (= 353 (get-in r [:model-check :states])))
    (is (every? holds? (vals (verdicts r))))))

(deftest ewd840
  (let [g (ms/explore 'writ.spec-demo.ewd840-spec {})
        r (check 'writ.spec-demo.ewd840-spec)]
    (testing "every one of the 192 initial states quint's init draws"
      (is (= 192 (at g 'init))))
    (is (= 495 (count (:states g))))
    (is (:ok r))
    (is (every? holds? (vals (verdicts r))))))

(deftest bakery
  ;; the reachable set's certificate G.mc kernel-checked, its init written out (writ-c7d.43)
  (let [r (spec/check 'writ.spec-demo.bakery-spec {:seed 1 :adequacy false :kernel {}})
        c (first (:invariants r))]
    (is (:ok r))
    (is (= 428 (get-in r [:model-check :states])))
    (is (= :proved (:verdict c)) (pr-str (:kernel c)))
    (is (= :kernel-checked (get-in c [:kernel :status])) (pr-str (:kernel c)))
    (is (re-find #"\.mc$" (str (get-in c [:kernel :certificate]))))))

(deftest lamport-mutex
  (testing "the .qnt's departures from the TLA+ spec break Mutex at two processes in 10 steps"
    (let [r (check 'writ.spec-demo.lamport-mutex-spec)
          s (first (:invariants r))]
      (is (= :violated (:verdict s)))
      (is (= 10 (count (filter #(and (:outcome %) (:env %)) (:states (:trace s))))))
      (is (true? (get-in s [:trace :meta :replayed]))))))

(deftest lamport-mutex-on-an-empty-cache
  ;; on an empty cache the check ran the code through its probes, and init's map came back
  ;; in another order when the violation was replayed than when the search reached it, so
  ;; the run did not replay and the verdict was :unproved (writ-r5m)
  (let [dir (str (System/getProperty "java.io.tmpdir") "/writ-r5m-" (System/nanoTime))
        r (spec/check 'writ.spec-demo.lamport-mutex-spec {:seed 1 :adequacy false :cache-dir dir})
        s (first (:invariants r))]
    (is (= :violated (:verdict s)) (pr-str (:why s)))
    (is (true? (get-in s [:trace :meta :replayed])))))
