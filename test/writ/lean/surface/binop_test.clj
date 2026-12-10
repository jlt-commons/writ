(ns writ.lean.surface.binop-test
  "Type-directed arithmetic, the Init-only half, as far as the elaborator alone
  reaches: Lean's binop% class operators, numeral defaulting and Nat's eagerly
  synthesized instances, with the definitions and tactic proofs that use them.
  The kernel evaluates in place of Ansatz's compiled functions.  Left out: the
  generic-carrier theorems (ring, Lean.Grind), and the checks of compiled code
  (nat-codegen-retains-concrete-runtime-operations,
  nat-operator-values-preserve-primitive-calling-conventions): writ has no
  code generation.

  Ported from Ansatz's test/ansatz/surface/binop_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs :refer [runs-to?]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.surface.elaborate :as el]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as proof]
            [writ.lean.tactic.simp :as simp]))

(use-fixtures :once cs/isolated-session)

(defn- elab-str [form]
  (e/->string (el/elaborate (a/env) form)))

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

(deftest nary-arithmetic-folds-left
  (binding [a/*verbose* false]
    (a/defn sum3 [a Nat b Nat c Nat] Nat (+ a b c))
    (is (runs-to? '(sum3 1 2 3) 6))
    (a/defn diff3 [a Int b Int c Int] Int (- a b c))
    (is (runs-to? '(diff3 10 2 3) 5))
    (is (runs-to? '(diff3 -10 2 3) -15))
    (testing "over Nat, only where the result cannot go below 0 (a Clojure body)"
      (a/defn diff3n [a Nat b Nat c Nat] Nat (if (<= (+ b c) a) (- a b c) 0))
      (is (runs-to? '(diff3n 10 2 3) 5))
      (is (runs-to? '(diff3n 1 2 3) 0)))))

(deftest explicit-type-forms-do-not-shadow-real-names
  (testing "`mul`/`add`/... are ordinary identifiers: a definition of that name still applies"
    ;; the (op T a b) forms fire only on that exact shape and only when the name resolves to
    ;; nothing. The env is restored afterwards: these definitions would otherwise shadow
    ;; `mul`/`add` for every later test.
    (let [saved @a/ansatz-env]
      (try
        (binding [a/*verbose* false]
          (a/defn mul [a Nat b Nat] Nat (* a b))
          (a/defn add [a Nat b Nat] Nat (+ a b))
          (is (runs-to? '(mul 3 4) 12))
          (is (runs-to? '(add 3 4) 7))
          (is (re-find #"mul" (elab-str '(forall [a Nat b Nat] (= Nat (mul a b) a))))))
        (finally (reset! a/ansatz-env saved))))))

(deftest apply-bridges-kernel-op-and-class-operator
  (testing "an explicit Nat.add goal still matches an Init lemma stated with HAdd"
    (binding [a/*verbose* false]
      (a/prove-theorem 'le-add-one '[n :- Nat]
                       '(<= Nat n (Nat.add n 1))
                       '[(apply Nat.le_add_right)])
      (is (cs/has? "le-add-one")))))

(deftest numeral-defaulting-waits-for-ordinary-inference
  (doseq [[carrier form] [["Nat" '(List.replicate 3 2)]
                          ["Int" '(List.cons 2 (List.nil Int))]]]
    (let [env (a/env)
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
    (let [term (el/elaborate (a/env) (cons op operands))
          [head args] (e/get-app-fn-args term)
          [inst-head inst-args] (e/get-app-fn-args (nth args 3))]
      (is (= method (name/->string (e/const-name head))))
      (is (= (+ 4 (count operands)) (count args)))
      (is (= ["Nat" "Nat" "Nat"] (mapv e/->string (take 3 args))))
      (is (= cls (name/->string (e/const-name inst-head))))
      (is (= ["Nat" inst] (mapv e/->string inst-args))))))

(deftest simp-packs-concrete-nat-operations
  (doseq [[primitive method lemma] [['Nat.add "HAdd.hAdd" 'Nat.add_eq]
                                    ['Nat.sub "HSub.hSub" 'Nat.sub_eq]
                                    ['Nat.mul "HMul.hMul" 'Nat.mul_eq]]
          only? [false true]]
    (let [target (el/elaborate (a/env)
                               (list 'forall '[f (arrow Nat Nat) x Nat y Nat]
                                     (list '= 'Nat (list 'f (list primitive 'x 'y)) 7)))
          [ps _] (proof/start-proof (a/env) target)
          ps (basic/intros ps ["f" "x" "y"])
          before (e/->string (:type (proof/current-goal ps)))
          ps (simp/simp ps (if only? [lemma] []) {:only? only?})
          after (e/->string (:type (proof/current-goal ps)))]
      ;; No hypothesis or reflexive goal can close this proof independently of simp.
      (is (.contains before (str primitive)))
      (is (.contains after method))
      (is (not (.contains after (str primitive)))))))

(deftest nat-instance-is-ready-before-dependent-argument-checking
  (let [target (el/elaborate
                (a/env)
                '(forall [P Prop xs (List Nat) hd Nat j Nat v Nat
                          h (= (Option Nat) (List.get?Internal xs j) (Option.some Nat v))
                          ih (forall [k Nat value Nat]
                                     (arrow (= (Option Nat) (List.get?Internal (List.cons Nat hd xs) k)
                                               (Option.some Nat value)) P))] P))
        [ps _] (proof/start-proof (a/env) target)
        ps (basic/intros ps ["P" "xs" "hd" "j" "v" "h" "ih"])
        ;; Inspect the application BEFORE strict/collecting finalization can synthesize
        ;; pending instances. A completed theorem alone does not establish this timing.
        ready? (fn []
                 (let [est (#'el/attach-elab-lctx (#'el/mk-elab-state (a/env))
                                                  (:lctx (proof/current-goal ps)))
                       partial (#'el/elab-term est '(ih (+ j 1) v))
                       index (first (e/get-app-args partial))
                       pending? (#'el/has-unsolved-mvar? est index)
                       term (#'el/elab-term est '(ih (+ j 1) v h))]
                   (is (= "HAdd.hAdd" (name/->string (e/const-name (e/get-app-fn index)))))
                   (is (e/app? term))
                   (not pending?)))
        postponed-hop (fn [est cls method A B C & args]
                        (let [u (#'el/type-sort-level est A)
                              v (#'el/type-sort-level est B)
                              w (#'el/type-sort-level est C)
                              goal (e/app* (e/const' (name/from-string cls) [u v w]) A B C)]
                          (apply e/app* (e/const' (name/from-string method) [u v w])
                                 A B C (#'el/inst-mvar! est goal) args)))]
    (is (ready?) "the instance must be ready while checking subsequent dependent arguments")
    (with-redefs-fn {#'el/elab-hop postponed-hop}
      #(is (not (ready?)) "control: disabling eager synthesis fails the readiness requirement"))))
