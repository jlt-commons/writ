(ns writ.lean.conformance-support
  "Shared runner for the Lean-conformance suites. A suite is a Lean reference file
  (every theorem accepted by Lean, with Lean's own proof) and a test that states the
  same theorems with the line-by-line translation of those scripts.

  Theorems that Lean proves but writ does not (yet) are listed as KNOWN GAPS with a
  one-line diagnosis: the suite stays green while it prints the score, fails when a
  passing theorem regresses, and fails when a known gap starts passing (so the list
  is kept honest).

  Each theorem is attempted synchronously: Ansatz ran it in a future with a timeout,
  but omega and simp fail on their own work budgets, and a cancelled future cannot
  stop a Chez thread.

  Ported from Ansatz's test/ansatz/conformance_support.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [is testing]]
            [writ.lean.core :as a]
            [writ.lean.test-env :as test-env]))

(defn attempt
  "Prove one `[name params statement tactics]`: :ok, or the failure message."
  [[nm params stmt tactics]]
  (try (a/prove-theorem nm params stmt tactics) :ok
       (catch Throwable t (or (ex-message t) (str (class t))))))

(defn run-suite
  "On a fresh Init env: eval `defs` (in namespace `ns-sym`), then attempt every theorem in
  order. Returns [[name result] …]."
  [ns-sym defs theorems]
  ;; These independent suites deliberately reset rather than extend a model; the session
  ;; is restored afterwards so a suite's declarations do not leak into later namespaces.
  (let [saved-env @a/ansatz-env
        saved-structs @a/structure-registry]
    (try
      (a/init! @test-env/env)
      (binding [a/*verbose* false
                *ns* (the-ns ns-sym)]
        (run! eval defs)
        (mapv (fn [t] [(first t) (attempt t)]) theorems))
      (finally
        (reset! a/ansatz-env saved-env)
        (reset! a/structure-registry saved-structs)))))

(defn check-suite
  "clojure.test assertions for a suite run. `known-gaps` maps theorem name → diagnosis."
  [suite-name results known-gaps]
  (let [passed (count (filter #(= :ok (second %)) results))]
    (println (str suite-name " conformance: " passed "/" (count results) " Lean scripts go through"
                  (when (seq known-gaps) (str " (" (count known-gaps) " known gaps)"))))
    (doseq [[nm r] results]
      (let [gap (get known-gaps nm)]
        (when (and (not= :ok r) (not gap))
          (println " " nm "-" (subs r 0 (min 300 (count r)))))
        (testing (str nm)
          (if gap
            (is (not= :ok r) (str nm " now passes: remove it from the known gaps (" gap ")"))
            (is (= :ok r))))))))
