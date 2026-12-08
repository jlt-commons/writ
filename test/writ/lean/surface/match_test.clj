(ns writ.lean.surface.match-test
  "Tests for match expression compilation through the elaborator.  Ansatz's
  theorem/define macro, decide and certified-rewrite cases need the tactics
  (step 3) and are not here yet.

  Ported from Ansatz's test/ansatz/surface/match_test.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.test-env :as test-env]
            [clojure.string]
            [clojure.test :refer [deftest testing is]]
            [writ.kernel.tc :as ktc]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.level :as lvl]
            [writ.lean.reduce :as red]
            [writ.lean.tc :as tc]
            [writ.lean.surface.elaborate :as elab]
            [writ.lean.surface.match :as match]))

;; ============================================================
;; Test environment
;; ============================================================

(def ^:private init-medium-env test-env/env)

(defn- require-env []
  (let [env @init-medium-env]
    (when-not env
      (throw (ex-info "bundled Init unavailable" {})))
    env))

(defn- whnf [env expr]
  (red/whnf env expr))

;; ============================================================
;; Match expression tests
;; ============================================================

(deftest flat-arm-grammar
  (let [env (require-env)]
    (doseq [form '[(match 0) (match 0 0 1 _)]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"pattern/result pairs"
                            (elab/elaborate env form))))
    (is (= '(([0 _] [1 2]) ([_ _] []))
           (match/flat-arms '([0 _] [1 2] [_ _] []))))
    (is (= 7 (e/lit-nat-val (whnf env (elab/elaborate env '(match [0] [0] 7 [_] 9))))))
    (doseq [[form msg] [['(match [] [] 0) #"at least one discriminant"]
                        ['(match [0 0] _ 1) #"vector of patterns"]
                        ['(match [0 0] [_] 1) #"number of patterns"]]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo msg (elab/elaborate env form))))))

(deftest explicit-match-checks-annotations
  (let [env (require-env)]
    (doseq [[form msg] [['(match-as Bool.true Nat Nat (true 1) (false 0)) #"input type mismatch"]
                        ['(match-as Bool.true Bool Nat (true Bool.true) (false Bool.false)) #"result type mismatch"]
                        ['(match-as Bool.true Bool UndeclaredType (true 1) (false 0)) #"UndeclaredType"]
                        ['(match-as 0 Nat Nat (zero 0 1)) #"expects \(ctor body"]]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo msg (elab/elaborate env form))))))

(deftest test-bool-match
  (testing "Match on Bool constants"
    (let [env (require-env)]
      (let [r (whnf env (elab/elaborate env '(match Bool.true
                                               Bool.false 0
                                               Bool.true 1)))]
        (is (e/lit-nat? r))
        (is (= 1 (e/lit-nat-val r))))
      (let [r (whnf env (elab/elaborate env '(match Bool.false
                                               Bool.false 0
                                               Bool.true 1)))]
        (is (e/lit-nat? r))
        (is (= 0 (e/lit-nat-val r)))))))

(deftest test-nat-match-zero-succ
  (testing "Match on Nat with zero and succ patterns"
    (let [env (require-env)]
      (let [r (whnf env (elab/elaborate env '(match Nat.zero
                                               Nat.zero 10
                                               (Nat.succ n) n)))]
        (is (e/lit-nat? r))
        (is (= 10 (e/lit-nat-val r))))
      (let [r (whnf env (elab/elaborate env '(match (Nat.succ (Nat.succ Nat.zero))
                                               Nat.zero 10
                                               (Nat.succ n) n)))]
        (is (e/lit-nat? r))
        (is (= 1 (e/lit-nat-val r)))))))

(deftest test-nat-literal-patterns
  (testing "Nat literal patterns desugar to zero/succ chains"
    (let [env (require-env)]
      (let [r0 (whnf env (elab/elaborate env '(match Nat.zero
                                                0 100 1 200 _ 999)))
            r1 (whnf env (elab/elaborate env '(match (Nat.succ Nat.zero)
                                                0 100 1 200 _ 999)))
            r2 (whnf env (elab/elaborate env '(match (Nat.succ (Nat.succ Nat.zero))
                                                0 100 1 200 _ 999)))]
        (is (= 100 (e/lit-nat-val r0)))
        (is (= 200 (e/lit-nat-val r1)))
        (is (= 999 (e/lit-nat-val r2)))))))

(deftest test-wildcard-pattern
  (testing "Wildcard pattern matches any constructor"
    (let [env (require-env)]
      (let [r (whnf env (elab/elaborate env '(match (Nat.succ Nat.zero)
                                               _ 42)))]
        (is (e/lit-nat? r))
        (is (= 42 (e/lit-nat-val r)))))))

(deftest test-match-in-lambda
  (testing "Match inside a lambda abstracts correctly"
    (let [env (require-env)
          term (elab/elaborate env '(lam [b Bool]
                                         (match b
                                           Bool.false 0
                                           Bool.true 1)))
          st (tc/mk-tc-state env)
          ty (tc/infer-type st term)]
      ;; Type should be Bool → Nat (after WHNF)
      (is (e/forall? ty))
      ;; Apply to Bool.true and reduce
      (let [applied (e/app term (e/const' (name/from-string "Bool.true") []))
            reduced (whnf env applied)]
        (is (= 1 (e/lit-nat-val reduced)))))))

(deftest test-match-type-checks
  (testing "Match result type-checks via kernel TypeChecker"
    (let [env (require-env)
          term (elab/elaborate env '(match (Nat.succ Nat.zero)
                                      Nat.zero 0
                                      (Nat.succ n) n))
          inferred (ktc/check (ktc/mk-tc env) term)]   ; STRICT well-typedness check
      ;; Should type-check without error
      (is (some? inferred))
      (is (not (clojure.string/includes? (e/->string term) "_expr.match_"))
          "pure elaboration inlines its generated matcher declaration"))))

(deftest test-list-match
  (testing "Match on List with head extraction"
    (let [env (require-env)
          list-nat (e/app (e/const' (name/from-string "List") [lvl/zero])
                          (e/const' (name/from-string "Nat") []))
          term (elab/elaborate-in-context
                env
                {42 {:tag :local :name "xs" :type list-nat}}
                '(match xs
                   List.nil 0
                   (List.cons x _) x))
          ;; Type check in context
          st (tc/mk-tc-state env)
          st (assoc st :lctx (red/lctx-add-local {} 42 "xs" list-nat))
          ty (tc/infer-type st term)
          ty-whnf (whnf env ty)]
      ;; Return type should be Nat
      (is (e/const? ty-whnf))
      (is (= (name/from-string "Nat") (e/const-name ty-whnf))))))

;; ============================================================
;; Nested pattern tests
;; ============================================================

(deftest test-nested-nat-patterns
  (testing "Nested Nat patterns (matching specific successor depths)"
    (let [env (require-env)]
      (let [r0 (whnf env (elab/elaborate env '(match Nat.zero
                                                0 0
                                                (Nat.succ Nat.zero) 1
                                                (Nat.succ (Nat.succ _)) 2)))
            r1 (whnf env (elab/elaborate env '(match (Nat.succ Nat.zero)
                                                0 0
                                                (Nat.succ Nat.zero) 1
                                                (Nat.succ (Nat.succ _)) 2)))
            r2 (whnf env (elab/elaborate env '(match (Nat.succ (Nat.succ Nat.zero))
                                                0 0
                                                (Nat.succ Nat.zero) 1
                                                (Nat.succ (Nat.succ _)) 2)))
            r5 (whnf env (elab/elaborate env '(match (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))))
                                                0 0
                                                (Nat.succ Nat.zero) 1
                                                (Nat.succ (Nat.succ _)) 2)))]
        (is (= 0 (e/lit-nat-val r0)))
        (is (= 1 (e/lit-nat-val r1)))
        (is (= 2 (e/lit-nat-val r2)))
        (is (= 2 (e/lit-nat-val r5)))))))

;; ============================================================
;; theorem and define macros
;; ============================================================

;; Pattern parsing tests
;; ============================================================

(deftest test-pattern-parsing
  (testing "Pattern parsing correctly identifies constructors vs variables"
    (let [env (require-env)]
      ;; Nat.zero is a constructor
      (let [p (match/parse-pattern env 'Nat.zero)]
        (is (= :ctor (:tag p))))
      ;; 'n' is a variable
      (let [p (match/parse-pattern env 'n)]
        (is (= :var (:tag p))))
      ;; _ is a wildcard
      (let [p (match/parse-pattern env '_)]
        (is (= :wildcard (:tag p))))
      ;; 42 is a nat literal
      (let [p (match/parse-pattern env 42)]
        (is (= :lit-nat (:tag p)))
        (is (= 42 (:val p))))
      ;; (Nat.succ n) is a constructor with variable arg
      (let [p (match/parse-pattern env '(Nat.succ n))]
        (is (= :ctor (:tag p)))
        (is (= 1 (count (:args p))))
        (is (= :var (:tag (first (:args p)))))))))

(deftest test-non-exhaustive-error
  (testing "Non-exhaustive patterns throw an error"
    (let [env (require-env)]
      ;; Match on Nat with only zero case — succ is missing
      (is (thrown-with-msg? Exception #"non-exhaustive"
                            (elab/elaborate env '(match Nat.zero
                                                   Nat.zero 0)))))))
