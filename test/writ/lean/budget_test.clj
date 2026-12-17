(ns writ.lean.budget-test
  "The time budget in the meta layer's loops (writ-ofz): whnf's steps, is-def-eq, omega's work
  and simp's loop poll it (config/check-system!, Lean's checkSystem), so one long call stops
  at the deadline instead of running on."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.kernel.env :as kenv]
            [writ.kernel.init-env :as init]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.tactic.omega.omega-m :as om]
            [writ.lean.tactic.simp :as simp]
            [writ.lean.tc :as tc]))

(use-fixtures :once core-support/isolated-session)

(defn- budget? [f]
  (try (f) false (catch clojure.lang.ExceptionInfo t (config/budget-error? t))))

(defn- ms-since [t0] (quot (- (System/nanoTime) t0) 1000000))

(def ^:private nat (e/const' (name/from-string "Nat") []))

(deftest whnf-stops-at-the-deadline
  (testing "an unchecked cyclic definition: one whnf call that never returns, stopped"
    (let [cyc (kenv/add-constant @init/env (env/mk-def (name/from-string "kcycm") [] nat
                                                       (e/const' (name/from-string "kcycm") [])
                                                       :hints 1))
          t0 (System/nanoTime)]
      (is (budget? #(config/with-deadline (+ t0 300000000)
                      (red/whnf cyc (e/const' (name/from-string "kcycm") []) nil))))
      ;; a deadline is a clock, so this is timed; the bound is loose, as a loaded machine
      ;; stretches the last heartbeats and the unwind, and what it guards is that whnf stops
      (is (< (ms-since t0) 10000) "soon after the budget, not run on"))))

(deftest whnf-stops-when-its-heartbeats-are-spent
  ;; writ-49w: counted, not timed, so the same call stops at the same heartbeat on any machine
  (let [cyc (kenv/add-constant @init/env (env/mk-def (name/from-string "kcych") [] nat
                                                     (e/const' (name/from-string "kcych") [])
                                                     :hints 1))
        hb (config/heartbeats-left 50000)
        t (config/with-limits hb nil
            (try (red/whnf cyc (e/const' (name/from-string "kcych") []) nil) nil
                 (catch clojure.lang.ExceptionInfo t t)))]
    (is (= :heartbeats (config/stop-limit t)))
    (is (= 50001 (config/heartbeats-spent hb 50000)))))

(deftest is-def-eq-stops-past-the-deadline
  (let [prop (e/sort' lvl/zero)
        lctx (red/lctx-add-local (red/empty-lctx) 42 "h" prop)
        mctx (meta/add-expr-mvar-decl meta/empty-context 1 prop lctx)
        st (tc/mk-tc-state-with-locals (env/empty-env) lctx)]
    (testing "with time left it unifies as before"
      (is (config/with-deadline (+ (System/nanoTime) 60000000000)
            (meta/is-def-eq mctx st (e/mvar 1) (e/fvar 42)))))
    (testing "past it, a run of unifications stops within a clock read's heartbeats"
      (is (budget? #(config/with-deadline (- (System/nanoTime) 1)
                      (dotimes [_ 5000] (meta/is-def-eq mctx st (e/mvar 1) (e/fvar 42)))))))))

(deftest omega-work-stops-past-the-deadline
  (is (budget? #(config/with-deadline (- (System/nanoTime) 1)
                  (binding [om/*work* (atom 0)]
                    (dotimes [_ 5000] (om/charge!))))))
  (is (nil? (binding [om/*work* (atom 0)] (dotimes [_ 5000] (om/charge!))))))

(deftest simp-stops-when-the-deadline-passes-inside-it
  ;; the deadline passes once simp has started: its loop, not run-tactic's check before it,
  ;; has to notice
  (let [simp-expr @#'simp/simp-expr-default*
        entered (atom 0)]
    (is (budget? (fn []
                   (with-redefs-fn {#'simp/simp-expr-default*
                                    (fn [& args]
                                      (when (= 1 (swap! entered inc)) (set! config/*deadline* (- (System/nanoTime) 1)))
                                      (apply simp-expr args))}
                     #(config/with-deadline (+ (System/nanoTime) 60000000000)
                        (a/prove-law '[a :- Nat, b :- Nat] '(= (+ (+ a 0) (+ b 0)) (+ a b)) '[(simp)]))))))
    (is (pos? @entered))))
