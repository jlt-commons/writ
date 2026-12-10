(ns writ.lean.surface.list-literal-test
  "Large list literals elaborate to Lean's balanced let tree, and an unsolved
  hole is reported as Lean reports it.  Ansatz has no direct tests of
  list_literal.clj or diagnostics.clj; these pin the behaviour the elaborator
  relies on.

  Ported from Ansatz's src/ansatz/surface/list_literal.clj and diagnostics.clj
  (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.surface.elaborate :as el]
            [writ.lean.surface.list-literal :as ll]
            [writ.lean.test-env :as test-env]))

(deftest shallow-spines
  (let [spine (fn [n] (reduce (fn [acc i] (list 'List.cons 'Nat i acc)) 'List.nil (range n)))]
    (testing "short spines and untyped spines are unchanged"
      (let [s (spine 10)] (is (identical? s (ll/shallow-spines s))))
      (let [untyped (reduce (fn [acc i] (list 'List.cons '_ i acc)) 'List.nil (range 70))]
        (is (= untyped (ll/shallow-spines untyped)))))
    (testing "a long spine becomes a let tree"
      (is (= 'let (first (ll/shallow-spines (spine 70))))))))

(deftest large-literal-body
  (let [env @test-env/env
        list-nat (e/app (e/const' (name/from-string "List") [lvl/zero]) (e/const' (name/from-string "Nat") []))
        form (vec (range 100))
        term (el/elaborate-in-context env nil form list-nat
                                      {:definition-body form :definition-ret list-nat})]
    (is (e/let? term) "the definition body is Lean's %[… | …] let tree")
    (is (some? (env/check-constant env (env/mk-def (name/from-string "bigLiteral") [] list-nat term))))))

(deftest unsolved-hole-diagnostic
  (let [ex (try (el/elaborate @test-env/env '(List.nil _)) nil
                (catch Exception ex ex))]
    (is (re-find #"don't know how to synthesize placeholder" (ex-message ex)))
    (is (= :placeholder (:problem (ex-data ex))))))
