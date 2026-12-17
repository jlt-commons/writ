(ns writ.quint-sweep-test
  "quint's fixtures and examples (Apache-2.0, Copyright 2022 Informal Systems) that the
  earlier conformance slices left pending, each with quint's verdict:
  testFixture/apalache/violateOnFive.qnt and deadlock.qnt, testFixture/simulator/
  properties.qnt, the escapedName module of integration-tests/veil.md,
  examples/classic/distributed/TeachingConcurrency (mutex.qnt and teaching.qnt, by their
  inductive invariants), ReliableBroadcast/reliablebc.qnt, TwoLayeredCache, and
  lean/Tests/TwoPhaseCommitSteps.lean (two_phase_commit's
  consistency by reachable induction)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.model-search :as ms]
            [writ.spec-demo.classic-tpc-inv-spec]
            [writ.spec-demo.quint-deadlock-spec]
            [writ.spec-demo.quint-escaped-name-spec]
            [writ.spec-demo.quint-imports-properties-spec]
            [writ.spec-demo.quint-properties-spec]
            [writ.spec-demo.quint-teaching-mutex-spec]
            [writ.spec-demo.quint-teaching-spec]
            [writ.spec-demo.quint-violate-on-five-spec]
            [writ.spec-demo.reliablebc-spec]
            [writ.spec-demo.two-layered-cache-spec]))

(defn- check
  ([s] (check s {}))
  ([s o] (spec/check s (merge {:seed 1 :adequacy false :cache false} o))))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

(defn- law [r nm] (first (filter #(= nm (str (:law %))) (:laws r))))

(defn- trace-values
  "The states a violation's trace reaches, after init: each value the environment's step
  left."
  [s]
  (vec (keep #(when (and (:outcome %) (:env %)) (:value %)) (:states (:trace s)))))

(defn- with-model-check
  "f run with spec-ns's model check given opts o in place of its own."
  [spec-ns o f]
  (let [e (get @spec/registry spec-ns)]
    (try (swap! spec/registry assoc-in [spec-ns :behaviour-model-checks] [o])
         (f)
         (finally (swap! spec/registry assoc spec-ns e)))))

(deftest violate-on-five
  ;; violate_on_five_symbolic.out and veil.md 'Bounded symbolic checks'
  (let [s 'writ.spec-demo.quint-violate-on-five-spec]
    (testing "inv holds in every execution of up to 3 steps (writ's :max-steps 4)"
      (with-model-check s {:max-steps 4}
        #(let [r (check s)]
           (is (= :inconclusive (:verdict (inv r 'inv))))
           (is (= {:kind :reached-depth-bound :depth 4} (get-in r [:model-check :termination]))))))
    (testing "inv fails after 4 steps, n going 1 to 5"
      (let [r (check s)
            i (inv r 'inv)]
        (is (= :violated (:verdict i)))
        (is (= [2 3 4 5] (trace-values i)))))))

(deftest deadlock
  ;; Apalache reports the state n = 5 as a deadlock, TLC and Veil do not (veil.md)
  (let [s 'writ.spec-demo.quint-deadlock-spec
        r (check s)
        found (brun/env-search (str s) nil 20 nil {})]
    (is (= :failed (:status (law r "quint-counters#deadlock"))))
    (is (= :proved (:verdict (inv r 'positive))))
    (is (= 'system (:deadlock found)))
    (is (= [1 2 3 4 5] (keep #(when (= :step (:kind %)) (:v %)) (rest (:positions found)))))))

(deftest observations
  ;; veil.md 'Observations': two is observed, negative never is; nonNegative and
  ;; belowFive hold, and importsProperties' belowTwo breaks where two is first reached
  (let [s 'writ.spec-demo.quint-properties-spec
        r (check s)
        seen (fn [p] (ms/explore s {:goal #(and (number? (:value %)) (p (:value %)))}))
        two (seen #(= 2 %))]
    (is (:ok r) (:message r))
    (is (= :proved (:verdict (inv r 'non-negative))))
    (is (= :proved (:verdict (inv r 'below-five))))
    (testing "two stops the search at the first state that reaches it"
      (is (= :found (get-in two [:termination :kind])))
      (is (= [0 1 2] (rest (map #(:value (nth (:states two) %)) ((:chain two) (get-in two [:termination :id])))))))
    (testing "no reachable state satisfies negative"
      (is (= :explored-all-reachable-states (get-in (seen neg?) [:termination :kind]))))
    (let [b (inv (check 'writ.spec-demo.quint-imports-properties-spec) 'below-two)]
      (is (= :violated (:verdict b)))
      (is (= [1 2] (trace-values b))))))

(deftest escaped-name
  ;; veil.md: `safety` is violated, and reported by that name
  (let [r (check 'writ.spec-demo.quint-escaped-name-spec)]
    (is (= :violated (:verdict (inv r 'safety))))
    (is (re-find #"invariant `safety`: broken" (:message r)))))

(deftest teaching-concurrency-mutex
  ;; quint verify mutex.qnt --inductive-invariant=inv: inv is inductive and gives
  ;; correctness; the kernel checks every obligation
  (let [r (check 'writ.spec-demo.quint-teaching-mutex-spec {:seed 42 :kernel {}})]
    (doseq [n '[inv correctness]
            :let [i (inv r n)]]
      (is (= :proved (:verdict i)) (str n))
      (is (= :kernel-checked (get-in i [:kernel :status])) (str n))
      (is (every? #(= :kernel-checked (:kernel %)) (:obligations i)) (str n)))
    (testing "once both are done no step is enabled: a deadlock, as TLC reports it"
      (is (= :failed (:status (law r "quint-teaching-mutex#deadlock")))))))

(deftest teaching-concurrency
  ;; quint verify teaching.qnt --inductive-invariant IndInv, at n = 5 and y drawn from
  ;; 0..10: IndInv is inductive and gives correctness.  The kernel checks the init step's
  ;; obligations; the steps' scripts exceed simp's recursion depth on the ring of five
  ;; records (writ-c7d.20)
  (let [r (check 'writ.spec-demo.quint-teaching-spec {:seed 42})]
    (is (:ok r) (:message r))
    (doseq [n '[ind-inv correctness]
            :let [i (inv r n)]]
      (is (= :proved (:verdict i)) (str n))
      (is (= 3 (count (:obligations i))))
      (is (every? #(= :proved (:status %)) (:obligations i)) (str n)))))

(deftest two-phase-commit-steps
  ;; TwoPhaseCommitSteps.lean: Inv, consistency and the nine facts that make it inductive,
  ;; holds at init and after each step, and gives consistency.  The prover proves 13 of
  ;; its 14 obligations; decides-on-commit's is proved too, but no trial meets its
  ;; hypothesis (all votes in, about one generated state in 65000) and the solver's model
  ;; of it leaves out the sets, so the proof has no witness and the law stays unmet
  ;; (writ-c7d.108).  The messages are keywords, since a set holding tuples is outside
  ;; symbolic evaluation (writ-c7d.107)
  (let [r (check 'writ.spec-demo.classic-tpc-inv-spec {:seed 42})]
    (doseq [n '[agreement consistency]
            :let [i (inv r n)
                  st (into {} (map (juxt #(last (re-find #":([a-z-]+)$" (str (:law %)))) :status)) (:obligations i))]]
      (is (= 7 (count st)) (str n))
      (is (= {:proved 6 :failed 1} (frequencies (vals st))) (str n st))
      (is (= :failed (st "decides-on-commit")) (str n))
      (is (:no-hypothesis (law r (str "classic-tpc-steps#invariant:" n ":system:decides-on-commit")))))))

(deftest reliable-broadcast
  ;; quint verify reliablebc.qnt --inductive-invariant IndInv: correctness and IndInv hold
  ;; in each of the 119 states reachable from the 8 initial states, proved by the reachable
  ;; set (the init law is not kernel-checked: its (set (map ..)), writ-c7d.43)
  (let [r (check 'writ.spec-demo.reliablebc-spec)]
    (is (= 119 (get-in r [:model-check :states])))
    (is (= :explored-all-reachable-states (get-in r [:model-check :termination :kind])))
    (is (= :proved (:verdict (inv r 'correctness))))
    (is (= :proved (:verdict (inv r 'ind-inv))))
    (testing "with no initial receiver no process can step: TLC's deadlock"
      (is (= :failed (:status (law r "reliablebc#deadlock")))))))

(deftest two-layered-cache
  ;; quint verify (Apalache, --max-steps 10): readAfterWrite and writeAfterWrite hold within
  ;; 10 steps, 3061 states; every reachable state (98288) is in writ.quint-fixtures-test
  (let [r (check 'writ.spec-demo.two-layered-cache-spec)]
    (is (= 3061 (get-in r [:model-check :states])))
    (is (= {:kind :reached-depth-bound :depth 11} (get-in r [:model-check :termination])))
    (is (= :inconclusive (:verdict (inv r 'read-after-write))))
    (is (= :inconclusive (:verdict (inv r 'write-after-write))))
    (testing "agreement: no lasso breaks it"
      (is (= [:tested] (map :verdict (:temporals r)))))))
