(ns writ.quint-temporal-test
  "The temporal properties of quint's examples/classic and testFixture (Apache-2.0,
  Copyright 2022 Informal Systems) under their fairness, each with quint's verdict: from
  integration-tests/veil.md, the .qnt's comments, or the theorem the example is of.
  temporalTest.qnt, ReadersWriters Liveness, DiningPhilosophers5's DeadlockProperty,
  DeadlockFreedom and LivelockFreedom, ewd840's liveness and falseLiveness,
  two_phase_commit's commitStays, and ewd426's convergence, closure and persistence; and
  lean/Tests/TemporalProofs.lean, ewd840's liveness by a ranking."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.walk :as walk]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.temporal :as tl]
            [writ.spec.behaviour :as bh]
            [writ.spec.liveness-rank :as rank]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-forms :as forms]
            [writ.trace :as trace]
            writ.spec-demo.classic-tpc-live-spec
            writ.spec-demo.dining-philosophers-live-spec
            writ.spec-demo.ewd426-3-spec
            writ.spec-demo.ewd426-4-spec
            writ.spec-demo.ewd426-spec
            [writ.spec-demo.ewd840-live-spec :as ewd]
            writ.spec-demo.ewd840-proof-spec
            writ.spec-demo.quint-eventually-spec
            writ.spec-demo.readers-writers-live-spec))

(use-fixtures :once core-support/isolated-session)

(defn- search [s nm x] (lv/search (str s) (str nm) x 20 {}))

(defn- verdict
  ([s nm] (verdict s nm {}))
  ([s nm x] (:verdict (search s nm x))))

(defn- tuples [vs k] (if (zero? k) [[]] (for [t (tuples vs (dec k)) v vs] (conj t v))))

(deftest temporal-test-qnt
  (let [s 'writ.spec-demo.quint-eventually-spec]
    (is (= :holds (verdict s 'eventually-one)))
    (testing "eventuallyZero: Veil's lasso, 1 to 5 and back to 1 (veil.md)"
      (let [t (lv/lasso-trace (str s) "eventually-zero" {} 20)
            loop-ns (keep #(when (nil? (:outcome %)) (get-in % [:value :n])) (drop (:loop t) (:states t)))]
        (is (= [1 2 3 4 5] loop-ns))
        (is (= {:n 1} (:value (nth (:states t) (:loop t)))))
        (is (= [] (trace/problems t)))))
    (testing "eventuallyFive: the .qnt's 'holds' is Apalache's reading, with no stuttering;
              under TLA+'s, as Veil and writ take it, the counter may stop short of 5"
      (is (= :violated (verdict s 'eventually-five))))))

(deftest readers-writers-liveness
  (let [s 'writ.spec-demo.readers-writers-live-spec]
    (doseq [p '[reads-1 reads-2 writes-1 writes-2 stops-reading-1 stops-reading-2 stops-writing-1 stops-writing-2]]
      (testing p (is (= :holds (verdict s p)))))
    (testing "the fairness is per actor: without TryRead(1)'s, actor 2 may hog the queue"
      (let [e (update (get @spec/registry s) :behaviour-fair
                      (fn [fs] (vec (remove #(= '[system :try-read {:actor 1}] (:form %)) fs))))
            p (lv/property e "reads-1")]
        (is (= :violated (:verdict (lv/violation (str s) (lv/state-graph (str s) {} 20 {}) p (lv/fairness e p)))))))
    (testing "a check: every property tested, none broken"
      (let [r (spec/check s {:seed 42 :adequacy false :cache false})]
        (is (:ok r))
        (is (every? #(= :tested (:verdict %)) (:temporals r)))))))

(deftest dining-philosophers-temporal
  (let [s 'writ.spec-demo.dining-philosophers-live-spec]
    (testing "DeadlockCondition is never reached, so eventually reaching it fails"
      (is (= :violated (verdict s 'deadlock-property))))
    (is (= :holds (verdict s 'deadlock-freedom)))
    (doseq [p (range 5)]
      (is (= :holds (verdict s (symbol (str "livelock-freedom-" p))))))))

(def ^:private ewd840-inputs
  "Every initial state quint's init draws at ewd840_3."
  (for [a (tuples [true false] 3) c (tuples [:white :black] 3) t [0 1 2]] {:active a :color c :tpos t}))

(deftest ewd840-temporal
  (let [s 'writ.spec-demo.ewd840-live-spec]
    (testing "liveness holds from each of the 192 initial states"
      (is (= {:holds 192} (frequencies (map #(verdict s 'liveness %) ewd840-inputs)))))
    (testing "falseLiveness does not"
      (is (some #(= :violated (verdict s 'false-liveness %)) ewd840-inputs))
      (let [x {:active [true true true] :color [:white :white :white] :tpos 0}
            t (lv/lasso-trace (str s) "false-liveness" x 20)
            lp (map :value (drop (:loop t) (:states t)))]
        (is (= [] (trace/problems t)))
        (testing "its loop has each node passive somewhere and never detects termination"
          (is (every? (fn [i] (some #(ewd/passive? % i) lp)) (range 3)))
          (is (not-any? #(writ.spec-demo.ewd840-spec/termination-detected? %) lp)))))))

(deftest two-phase-commit-commit-stays
  (let [s 'writ.spec-demo.classic-tpc-live-spec]
    (is (= :holds (verdict s 'commit-stays)))
    (testing "a stability that fails, for the form: once a vote is in, the coordinator works on"
      (let [p (forms/parse-temporal 'q '(always (=> (fn [s] (seq (:votes s))) (always (fn [s] (= :working (:coordinator s)))))) [])
            r (lv/violation (str s) (lv/state-graph (str s) {} 20 {}) p [])]
        (is (= :violated (:verdict r)))
        (is (nil? (:loop r)))
        (is (= [:working :aborted] (map (comp :coordinator :v) (take-last 2 (filter :outcome (:positions r))))))))))

(deftest ewd426-self-stabilization
  (testing "three states, every initial state"
    (is (= {:holds (* 3 729)}
           (frequencies (for [x (tuples [0 1 2] 6) p '[convergence closure persistence]]
                          (verdict 'writ.spec-demo.ewd426-3-spec p {:system x}))))))
  (testing "four states, every initial state (init sets the bottom up and the top down)"
    (let [ms (for [x [false true] u [false true]] {:x x :up u})
          xs (for [t (tuples ms 6) :when (and (:up (t 0)) (not (:up (t 5))))] {:system t})]
      (is (= {:holds (* 3 (count xs))}
             (frequencies (for [x xs p '[convergence closure persistence]] (verdict 'writ.spec-demo.ewd426-4-spec p x)))))))
  (testing "K = 7 states, a sample of the 7^6 initial states"
    (let [xs (take 150 (take-nth 701 (tuples (range 7) 6)))]
      (is (every? #{:holds :bounded}
                  (for [x xs p '[convergence closure persistence]] (verdict 'writ.spec-demo.ewd426-spec p {:system x})))))))

(deftest the-nested-forms
  (is (= :stable (get-in (forms/parse-temporal 'p '(always (=> (fn [s] true) (always (fn [s] true)))) []) [:formula :kind])))
  (is (= :eventually-always (get-in (forms/parse-temporal 'p '(eventually (always (fn [s] true))) []) [:formula :kind])))
  (is (= 2 (count (get-in (forms/parse-temporal 'p '(leads-to (and (infinitely-often (fn [s] true)) (always (eventually (fn [s] false)))) (fn [s] true)) []) [:formula :rs]))))
  (is (= {:event :try-read :at 'system :with {:actor 1}} (forms/parse-action '[system :try-read {:actor 1}])))
  (testing "a rank proves none of them"
    (is (thrown? Exception (forms/parse-temporal 'p '(eventually (always (fn [s] true))) [:rank '(fn [s] 0)]))))
  (testing "◇□ fails where a fair loop visits a state that breaks it"
    (let [s "writ.spec-demo.quint-eventually-spec"
          p (forms/parse-temporal 'q '(eventually (always (fn [s] (< (:n s 0) 5)))) [:fair '[[:weak tick]]])
          e (get @spec/registry (symbol s))
          g (lv/state-graph s {} 20 {})]
      (is (= :violated (:verdict (lv/violation s g p (lv/fairness e p)))))
      (is (= :holds (:verdict (lv/violation s g (forms/parse-temporal 'q '(eventually (always (fn [s] (< (:n s 0) 6)))) []) [])))))))

(defn- clj-of
  "A law's body as Clojure: writ's (=> a b) as (or (not a) b)."
  [body]
  (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'or (list 'not (second %)) (nth % 2)) %) body))

(deftest ewd840-liveness-by-its-rank
  ;; TemporalProofs.lean proves it for every N; writ states the same proof at the N the spec
  ;; fixes, Typed as the region's type: its prover proves each obligation, the kernel checks
  ;; each and the composition
  (let [s 'writ.spec-demo.ewd840-proof-spec
        e (get @spec/registry s)
        pl (rank/plan (assoc (bh/law-ctx e) :spec-ns s) (first (lv/properties e)))
        states (for [a (tuples [true false] 3) c (tuples [:white :black] 3) t [0 1 2] tc [:white :black]]
                 {:active a :color c :tpos t :tcolor tc})]
    (is (= [] (:unstated pl)))
    (testing "each obligation holds of every one of the 384 states of the type"
      (doseq [l (:laws pl)
              :let [[_ [_ t] body] (:prop l)
                    f (binding [*ns* (find-ns s)] (eval (list 'fn ['in] (clj-of body))))]
              :when (not= 'Any t)]
        (is (every? #(boolean (f %)) states) (str (:name l)))))
    (testing "the kernel checks the composition: the obligations give liveness"
      (laws/ensure-session!)
      (let [{:keys [ps ts fair kind within? strong?]} pl]
        (is (every? tl/allowed-axioms (:axioms (tl/spec-system! 'ewd840.liveness ps ts fair kind within? strong?))))))
    (testing "the check: proved, each obligation checked by the kernel"
      (let [r (spec/check s {:seed 42 :adequacy false :cache false :kernel {:budget-ms 180000}})
            p (first (:temporals r))]
        (is (= :proved (:verdict p)) (str (:reasons p)))
        (is (= 14 (count (:obligations p))))
        ;; the states are Typed, a closed record (the proof compares whole states): writ's
        ;; prover does not read Closed, so it proves the obligations that need not, and the
        ;; kernel checks every one
        (is (every? #(#{:proved :tested} (:status %)) (:obligations p)) (str (:obligations p)))
        (is (every? #(= :kernel-checked (:kernel %)) (:obligations p)) (str (:obligations p)))
        (is (= :kernel-checked (get-in p [:kernel :status])))
        (is (re-find #"obligations proved and kernel-checked" (:text p)))))))
