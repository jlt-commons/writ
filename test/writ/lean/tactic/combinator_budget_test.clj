(ns writ.lean.tactic.combinator-budget-test
  "try, <|>, first and repeat catch a tactic's failure, not the time budget running out (Lean's
  tryCatch leaves runtime exceptions to tryCatchRuntimeEx)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.tactic.basic :as basic]))

(defn- fails [_] (throw (ex-info "no" {:kind :tactic-error})))
(defn- over-budget [_] (throw (ex-info "the proof's heartbeat budget ran out" {:kind :writ.lean/budget :limit :heartbeats})))
(defn- kernel-over-budget [_] (throw (ex-info "the kernel's time budget ran out" {:kernel/error :deadline})))
(def ^:private ps {:goals [1]})

(defn- budget? [f]
  (try (f) false (catch clojure.lang.ExceptionInfo e (= "budget" (re-find #"budget" (ex-message e))))))

(deftest a-failure-is-caught
  (is (= ps (basic/try-tac ps fails)))
  (is (= {:goals []} (basic/or-else ps fails (constantly {:goals []}))))
  (is (= {:goals []} (basic/first-tac ps fails (constantly {:goals []}))))
  (is (= ps (basic/repeat-tac ps fails))))

(deftest the-budget-is-not
  (doseq [t [over-budget kernel-over-budget]]
    (testing (pr-str t)
      (is (budget? #(basic/try-tac ps t)))
      (is (budget? #(basic/or-else ps t (constantly {:goals []}))))
      (is (budget? #(basic/first-tac ps t (constantly {:goals []}))))
      (is (budget? #(basic/repeat-tac ps t))))))
