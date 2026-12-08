(ns writ.lean.instance-test
  "Typeclass instance synthesis against Lean's Init registry.

  Ported from Ansatz's test/ansatz/tactic/instance_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest testing is]]
            [writ.lean.config :as config]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.tactic.instance :as inst]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]))

(defn- require-env [] @test-env/env)

(def ^:private test-index (delay (inst/index-for (require-env))))

;; --- basic instance lookup ------------------------------------------------------------

(deftest test-get-instances
  (testing "Instance index has candidates for common classes"
    (let [idx @test-index]
      (is (seq (inst/get-instances idx (name/from-string "Add"))) "Add should have instances")
      (is (seq (inst/get-instances idx (name/from-string "Decidable"))) "Decidable should have instances")
      (is (seq (inst/get-instances idx (name/from-string "BEq"))) "BEq should have instances"))))

;; --- instance synthesis for Nat ---------------------------------------------------------

(deftest test-synthesize-add-nat
  (testing "Synthesize Add Nat instance"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat (e/const' (name/from-string "Nat") [])
          goal (e/app (e/const' (name/from-string "Add") [lvl/zero]) nat)
          result (inst/synthesize* st env @test-index goal 0)]
      (is (some? result) "Should find Add Nat instance")
      (when result
        (is (e/const? (e/get-app-fn result)) "Result should be a constant application")))))

(deftest test-synthesize-decidable-eq-nat
  (testing "Synthesize DecidableEq Nat"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          nat (e/const' (name/from-string "Nat") [])
          goal (e/app (e/const' (name/from-string "DecidableEq") [(lvl/succ lvl/zero)]) nat)
          result (inst/synthesize* st env @test-index goal 0)]
      (is (some? result) "Should find DecidableEq Nat instance"))))

;; --- TSV loading ----------------------------------------------------------------------

(deftest test-load-instance-tsv
  ;; Ansatz reads an optional full-Init dump (resources/instances.tsv); here a small file
  (testing "Load instance registry from TSV"
    (let [f (java.io.File/createTempFile "instances" ".tsv")]
      (try
        (spit f "LE\tinstLENat\t1000\nLT\tinstLTNat\t1000\nLE\tinstLEInt\t1000\n")
        (let [idx (inst/load-instance-tsv (.getPath f))]
          (is (map? idx))
          (is (= 2 (count idx)))
          (is (= ["instLEInt" "instLENat"]
                 (mapv (comp str :name) (inst/get-instances idx (name/from-string "LE"))))
              "LE should have instances from TSV, newest first"))
        (finally (io/delete-file f true))))))

;; --- negative tests -------------------------------------------------------------------

(deftest test-synthesize-nonexistent
  (testing "Synthesis fails for nonexistent class"
    (let [env (require-env)
          st (tc/mk-tc-state env)
          goal (e/app (e/const' (name/from-string "NonexistentClass") [lvl/zero])
                      (e/const' (name/from-string "Nat") []))]
      (is (nil? (inst/synthesize* st env @test-index goal 0)) "Should return nil for unknown class"))))

;; --- Lean's registry: order, selection, and which index a session uses ----------------

(deftest test-parse-instance-tsv-order
  (testing "Lean's try order: higher priority first, most recently declared first among equals"
    (let [idx (inst/parse-instance-tsv ["C\tearly\t1000" "C\tlow\t100" "C\tlate\t1000" "C\thigh\t2000"])]
      (is (= ["high" "late" "early" "low"]
             (mapv (comp str :name) (inst/get-instances idx (name/from-string "C")))))))
  (testing "a re-registered instance (a re-exporting module) is one instance, at its first registration"
    (let [idx (inst/parse-instance-tsv ["C\ta\t1000" "C\tb\t1000" "C\ta\t1000"])]
      (is (= ["b" "a"] (mapv (comp str :name) (inst/get-instances idx (name/from-string "C")))))))
  (testing "present? drops what the env does not have (a full-Init registry over a smaller tier)"
    (let [idx (inst/parse-instance-tsv ["C\ta\t1000" "C\tb\t1000" "D\tc\t1000"] #{"a" "c"})]
      (is (= ["a"] (mapv (comp str :name) (inst/get-instances idx (name/from-string "C")))))
      (is (= ["c"] (mapv (comp str :name) (inst/get-instances idx (name/from-string "D"))))))))

(deftest test-candidates-keyed-on-the-carrier
  (let [env (require-env)
        goal (e/app* (e/const' (name/from-string "OfNat") [lvl/zero])
                     (e/const' (name/from-string "Nat") []) (e/lit-nat 5))
        names (mapv str (inst/candidates env @test-index goal))]
    (testing "Lean's DiscrTree selection: the Nat instance, none keyed on another carrier"
      (is (= "instOfNatNat" (first names)))
      (is (not-any? #{"instOfNat" "Fin.instOfNat" "BitVec.instOfNat"} names)))
    (testing "a goal whose carrier is not known yet keeps every OfNat instance"
      (let [st (tc/mk-tc-state env)
            mctx (meta/add-expr-mvar-decl meta/empty-context 77 (e/sort' (lvl/succ lvl/zero)) (:lctx st))
            ctx (#'inst/synth-ctx env @test-index)
            open-goal (e/app* (e/const' (name/from-string "OfNat") [lvl/zero]) (e/mvar 77) (e/lit-nat 5))]
        (is (< (count names) (count (#'inst/get-instances* ctx mctx st open-goal))))))))

(deftest test-index-for-reads-the-env-not-the-process
  (let [env (require-env)
        saved @state/instance-index
        registry {(name/from-string "Nonempty") [{:name (name/from-string "instNonemptyOfInhabited") :priority 1000}]}]
    (try
      (is (identical? registry (inst/index-for (env/with-extension env :instances registry)))
          "the registry ON the env is the instance table — Lean's environment extension")
      (reset! state/instance-index registry)
      (is (not (identical? registry (inst/index-for env)))
          "a process-global registry never answers for an env that does not carry it")
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"no instance registry"
                            (inst/index-for (env/with-extension env :instances nil))))
      (is (= {} (inst/index-for (env/with-extension env :instances {}))))
      (finally (reset! state/instance-index saved)))))

(deftest test-add-instance-registers-on-the-env
  (let [env (env/with-extension (require-env) :instances nil)
        inst (name/from-string "instNonemptyOfInhabited")
        env' (inst/add-instance env inst)
        entries (inst/get-instances (inst/index-for env') (name/from-string "Nonempty"))]
    (is (= [{:name inst :priority 1000}] (map #(select-keys % [:name :priority]) entries))
        "only the explicit registration is added")
    (is (= 1000 (:priority (first entries))) "Lean's default priority")
    (is (nil? (env/get-extension env :instances nil)) "the original env is untouched")
    (is (= [{:name inst :priority 10}]
           (map #(select-keys % [:name :priority])
                (filter #(= inst (:name %))
                        (inst/get-instances (inst/index-for (inst/add-instance env' inst :priority 10))
                                            (name/from-string "Nonempty")))))
        "re-registering replaces the entry with the requested priority")))

(deftest add-instance-orders-equal-priorities-newest-first
  (let [cls (name/from-string "Nonempty")
        older (name/from-string "instNonemptyOfInhabited")
        newer (name/from-string "instNonemptyOfMonad")
        base (env/with-extension (require-env) :instances {})
        registered (-> base
                       (inst/add-instance older :priority 1000)
                       (inst/add-instance newer :priority 1000))]
    (is (= [{:name newer :priority 1000} {:name older :priority 1000}]
           (map #(select-keys % [:name :priority]) (inst/get-instances (inst/index-for registered) cls)))
        "Lean tries the most recent registration first among equal priorities")
    (is (= [{:name older :priority 1000} {:name newer :priority 10}]
           (map #(select-keys % [:name :priority])
                (inst/get-instances (inst/index-for (inst/add-instance registered newer :priority 10)) cls)))
        "re-registration changes priority without duplicating or dropping candidates")
    (testing "re-registering at the old priority keeps the registration order (Lean's insertVal
              replaces in place), so the older instance stays behind the newer one"
      (is (= [newer older]
             (map :name (inst/get-instances
                         (inst/index-for (-> registered
                                             (inst/add-instance older :priority 10)
                                             (inst/add-instance older :priority 1000)))
                         cls)))))))

(deftest register-instance-makes-the-declaration-instance-reducible
  (let [n (name/from-string "instNonemptyOfInhabited")
        env (inst/register-instance (env/with-extension (require-env) :instances {}) n)]
    (is (= "instanceReducible" (get (env/get-extension env :reducibility-status) (str n))))
    (is (= [n] (map :name (inst/get-instances (inst/index-for env) (name/from-string "Nonempty")))))))

;; --- DecidableEq instances with arguments (Lean keys them by the unfolded conclusion) ----

(deftest test-synthesize-decidable-eq-with-arguments
  ;; `T : Nat → Type` with `instT : (n : Nat) → DecidableEq (T n)` — the shape of
  ;; `instDecidableEqFin`.
  (let [nm name/from-string
        c (fn [s & ls] (e/const' (nm s) (vec ls)))
        u1 (lvl/succ lvl/zero)
        type0 (e/sort' u1)
        T (fn [n] (e/app (c "T") n))
        env (-> (require-env)
                (env/check-constant (env/mk-axiom (nm "T") [] (e/forall' "n" (c "Nat") type0 :default)))
                (env/check-constant (env/mk-axiom (nm "instT") []
                                                  (e/forall' "n" (c "Nat")
                                                             (e/app (c "DecidableEq" u1) (T (e/bvar 0)))
                                                             :default))))
        idx (inst/parse-instance-tsv ["DecidableEq\tinstT\t1000"])]
    (testing "DecidableEq (T 3) matches instT at its declared conclusion"
      (let [r (inst/synthesize* (tc/mk-tc-state env) env idx
                                (e/app (c "DecidableEq" u1) (T (e/lit-nat 3))) 0)]
        (is (= (e/app (c "instT") (e/lit-nat 3)) r))))
    (testing "Decidable (x = y) at T n is answered by the DecidableEq instance applied to x y"
      (let [n (e/fvar 900)
            st (tc/mk-tc-state-with-locals env {900 {:name "n" :type (c "Nat")}
                                                901 {:name "x" :type (T n)}
                                                902 {:name "y" :type (T n)}})
            goal (e/app (c "Decidable") (e/app* (c "Eq" u1) (T n) (e/fvar 901) (e/fvar 902)))
            r (inst/synthesize* st env idx goal 0)]
        (is (some? r))
        (is (= "instT" (str (e/const-name (e/get-app-fn r)))))
        (is (tc/is-def-eq st (tc/infer-type st r) goal))))))

(deftest test-instance-search-does-not-truncate
  (let [nm name/from-string
        c (fn [s] (e/const' (nm s) []))
        goal (e/app (c "CapClass") (c "Nat"))
        env (-> (require-env)
                (env/check-constant (env/mk-axiom (nm "CapClass") []
                                                  (e/forall' "α" (e/sort' (lvl/succ lvl/zero))
                                                             (e/sort' lvl/zero) :default)))
                (env/check-constant (env/mk-axiom (nm "capBlocked") []
                                                  (e/forall' "h" (c "False") goal :inst-implicit)))
                (env/check-constant (env/mk-axiom (nm "capAnswer") [] goal)))
        idx {(nm "CapClass") [{:name (nm "capBlocked")} {:name (nm "capAnswer")}]}]
    (is (= (c "capAnswer") (inst/synthesize env idx goal)))))

(deftest test-instance-priority-precedes-specificity
  (let [env (require-env)
        goal (e/app* (e/const' (name/from-string "OfNat") [lvl/zero])
                     (e/const' (name/from-string "Nat") []) (e/lit-nat 0))
        candidates [{:name (name/from-string "instOfNatNat") :priority 1000}
                    {:name (name/from-string "Zero.toOfNat0") :priority 2000}]]
    (is (some? (env/lookup env (name/from-string "Zero.toOfNat0"))))
    (is (= ["Zero.toOfNat0" "instOfNatNat"]
           (mapv str (inst/candidates env {(name/from-string "OfNat") candidates} goal))))))

(deftest test-instance-errors-propagate
  (let [env (require-env)
        goal (e/app (e/const' (name/from-string "Add") [lvl/zero])
                    (e/const' (name/from-string "Nat") []))
        failure (NullPointerException. "injected synthesis bug")]
    (testing "candidate reduction does not turn bugs into another instance"
      ;; tryResolve's unification (a mismatch is nil or an ExceptionInfo; anything else is a bug)
      (with-redefs-fn {#'meta/is-def-eq (fn [& _] (throw failure))}
        #(is (thrown-with-msg? NullPointerException #"injected synthesis bug"
                               (inst/synthesize env @test-index goal)))))
    (testing "exceeding the resource bound is an error naming it, not a missing instance"
      (binding [config/*synth-max-steps* 0]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"\*synth-max-steps\*"
                              (inst/synthesize env @test-index goal)))))))

(deftest test-invalid-instance-priority-fails
  (is (thrown? NumberFormatException (inst/parse-instance-tsv ["C\tbroken\tnot-a-priority"]))))

(deftest test-incompatible-instance-universe-backtracks
  ;; Regression: valid Lean declarations; the Type candidate must not be applied to a Prop.
  (let [nm name/from-string
        c (fn [s] (e/const' (nm s) []))
        prop (e/sort' lvl/zero)
        type0 (e/sort' (lvl/succ lvl/zero))
        u (nm "u")
        add-ax (fn [en s ty] (env/check-constant en (env/mk-axiom (nm s) [] ty)))
        env (-> (env/empty-env)
                (env/with-extension :instances {})
                (env/check-constant
                 (env/mk-axiom (nm "RegrU") [u]
                               (e/forall' "A" (e/sort' (lvl/param u)) prop :default)))
                (add-ax "regrP" prop)
                (add-ax "regrTypeInst"
                        (e/forall' "A" type0
                                   (e/app (e/const' (nm "RegrU") [(lvl/succ lvl/zero)])
                                          (e/bvar 0)) :implicit))
                (add-ax "regrPropInst"
                        (e/forall' "A" prop
                                   (e/app (e/const' (nm "RegrU") [lvl/zero])
                                          (e/bvar 0)) :implicit)))
        goal (e/app (e/const' (nm "RegrU") [lvl/zero]) (c "regrP"))
        bad {:name (nm "regrTypeInst") :priority 1100}
        good {:name (nm "regrPropInst") :priority 1000}
        expected (e/app (c "regrPropInst") (c "regrP"))]
    (doseq [[label resolve] [["tabled" #(inst/synthesize* %1 env %2 goal 0)]]]
      (testing label
        (is (nil? (resolve (tc/mk-tc-state env) {(nm "RegrU") [bad]}))
            "an incompatible candidate is an ordinary mismatch")
        (let [st (tc/mk-tc-state env)
              result (resolve st {(nm "RegrU") [bad good]})]
          (is (= expected result) "search continues to the compatible candidate")
          (when result
            (is (tc/is-def-eq st (tc/infer-type st result) goal))
            (is (some? (env/check-constant
                        env (env/mk-thm (nm (str "regrChecked" label)) [] goal result)))
                "the successful proof passes kernel admission")))))))

(deftest test-direct-search-reports-resource-exhaustion
  ;; A direct synthesize* call whose search runs out of steps is exhausted, not negative: it names
  ;; the bound (Lean's checkSystem throws on heartbeats), while the full search succeeds.
  (let [env (require-env)
        goal (e/app (e/const' (name/from-string "Decidable") [])
                    (e/app* (e/const' (name/from-string "And") [])
                            (e/const' (name/from-string "True") []) (e/const' (name/from-string "True") [])))
        dec (name/from-string "Decidable")
        idx {dec [{:name (name/from-string "instDecidableAnd") :priority 1000}
                  {:name (name/from-string "instDecidableTrue") :priority 1000}]}]
    (binding [config/*synth-max-steps* 1]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"resource bound"
                            (inst/synthesize* (tc/mk-tc-state env) env idx goal 0))))
    (is (some? (inst/synthesize* (tc/mk-tc-state env) env idx goal 0)))))

(deftest registered-instances-only
  (let [base (require-env)
        nat (e/const' (name/from-string "Nat") [])
        goal (e/app (e/const' (name/from-string "Add") [lvl/zero]) nat)
        empty-env (env/with-extension base :instances {})
        raw-env (env/with-extension base :instances nil)]
    (testing "declarations with instance-like names do not populate an empty registry"
      (is (some? (env/lookup base (name/from-string "instAddNat"))))
      (is (some? (inst/synthesize* (tc/mk-tc-state base) base (inst/index-for base) goal 0)))
      (is (nil? (inst/synthesize* (tc/mk-tc-state empty-env) empty-env {} goal 0))))
    (testing "synthesis without an environment registry fails loudly"
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"no instance registry"
                            (inst/synthesize* (tc/mk-tc-state raw-env) raw-env @test-index goal 0))))
    (testing "scoped Classical instances are absent from the bundled global registry"
      (is (not-any? #(= "Classical.propDecidable" (str (:name %)))
                    (mapcat val (inst/index-for base)))))))

(deftest resolve-and-verify-decidable
  (let [env (require-env)
        nat (e/const' (name/from-string "Nat") [])
        prop (e/app* (e/const' (name/from-string "Eq") [(lvl/succ lvl/zero)]) nat (e/lit-nat 2) (e/lit-nat 2))
        r (inst/resolve-decidable env prop)]
    (is (= "instDecidableEqNat" (str (e/const-name (e/get-app-fn r)))))
    (is (inst/verify-instance env prop r))))
