(ns writ.lean.surface.binop-test
  "Type-directed arithmetic, the Init-only half, as far as the elaborator alone
  reaches: Lean's binop% class operators, numeral defaulting and Nat's eagerly
  synthesized instances.  Ansatz's cases that define functions, prove theorems
  or compile code wait for the front end, the tactics and codegen.

  Ported from Ansatz's test/ansatz/surface/binop_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.surface.elaborate :as el]
            [writ.lean.test-env :as test-env]))

(defn- elab-str [form]
  (e/->string (el/elaborate @test-env/env form)))

(deftest explicit-type-arithmetic-on-nat
  (testing "Nat +, -, * use class operators; power and division retain concrete mappings"
    (is (re-find #"HMul\.hMul" (elab-str '(forall [a Nat b Nat] (= Nat (mul Nat a b) a)))))
    (is (re-find #"HAdd\.hAdd" (elab-str '(forall [a Nat b Nat] (= Nat (add Nat a b) a)))))
    (is (re-find #"HSub\.hSub" (elab-str '(forall [a Nat b Nat] (= Nat (sub Nat a b) a)))))
    (is (re-find #"Nat\.div" (elab-str '(forall [a Nat b Nat] (= Nat (div Nat a b) a)))))
    (is (re-find #"Nat\.pow" (elab-str '(forall [a Nat b Nat] (= Nat (pow Nat a b) a))))))
  (testing "and agrees with the operator spelling"
    (is (= (elab-str '(forall [a Nat b Nat] (= Nat (mul Nat a b) a)))
           (elab-str '(forall [a Nat b Nat] (= Nat (* a b) a)))))))

(deftest numeral-defaulting-waits-for-ordinary-inference
  (doseq [[carrier form] [["Nat" '(List.replicate 3 2)]
                          ["Int" '(List.cons 2 (List.nil Int))]]]
    (let [env @test-env/env
          term (el/elaborate env form)
          type (e/app (e/const' (name/from-string "List") [lvl/zero])
                      (e/const' (name/from-string carrier) []))]
      (is (some? (env/check-constant
                  env (env/mk-def (name/from-string (str "numeralDefault" carrier))
                                  [] type term)))))))

(deftest nat-operators-use-lean-instances
  (doseq [[op method cls inst] [['+ "HAdd.hAdd" "instHAdd" "instAddNat"]
                                ['- "HSub.hSub" "instHSub" "instSubNat"]
                                ['* "HMul.hMul" "instHMul" "instMulNat"]]
          operands [[] [2] [2 3]]]
    (let [term (el/elaborate @test-env/env (cons op operands))
          [head args] (e/get-app-fn-args term)
          [inst-head inst-args] (e/get-app-fn-args (nth args 3))]
      (is (= method (name/->string (e/const-name head))))
      (is (= (+ 4 (count operands)) (count args)))
      (is (= ["Nat" "Nat" "Nat"] (mapv e/->string (take 3 args))))
      (is (= cls (name/->string (e/const-name inst-head))))
      (is (= ["Nat" inst] (mapv e/->string inst-args))))))
