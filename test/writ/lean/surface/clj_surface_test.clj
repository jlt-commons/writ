(ns writ.lean.surface.clj-surface-test
  "The elaborator's Clojure surface mode on its own: nil checks that mean the
  same in Clojure and Lean elaborate to Option.elim / Option.isSome /
  List.isEmpty, and those that do not are refused with Ansatz's reasons.  The
  cases mirror Ansatz's test/ansatz/surface/nil_check_test.clj and
  clj_refusals_test.clj, which go through a/defn; here the body is elaborated
  directly in a local context, with the :clj-surface? option a/defn sets.

  Ported from Ansatz's test/ansatz/surface/nil_check_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.surface.elaborate :as el]
            [writ.lean.test-env :as test-env]))

(defn- elab-body
  "Elaborate `body` in Clojure surface mode with locals `binders` ([[sym type-form] ...])."
  [binders body]
  (let [lctx (reduce (fn [lctx [i [s t]]]
                       (assoc lctx (+ 500 i)
                              {:tag :local :id (+ 500 i) :name (str s)
                               :type (el/elaborate-in-context @test-env/env lctx t)}))
                     (sorted-map) (map-indexed vector binders))]
    (el/elaborate-in-context @test-env/env lctx body nil {:clj-surface? true})))

(defn- head-name [x]
  (let [[h _] (e/get-app-fn-args x)]
    (when (e/const? h) (name/->string (e/const-name h)))))

(defn- reason [binders body]
  (try (elab-body binders body) :accepted
       (catch Exception ex
         (or (:reason (ex-data ex)) (throw ex)))))

(deftest kernel-terms
  (testing "if-some / if-let are Option.elim o else (fun x => then)"
    (is (= "Option.elim" (head-name (elab-body '[[o (Option Nat)]] '(if-some [x o] (+ x 1) 0)))))
    (is (= "Option.elim" (head-name (elab-body '[[o (Option Nat)]] '(if-let [x o] (* x 2) 7)))))
    (let [[_ args] (e/get-app-fn-args (elab-body '[[o (Option Nat)]] '(if-some [x o] (+ x 1) 0)))
          then (nth args 4)]
      (is (e/lam? then) "the then branch binds x")
      (is (= "Nat" (head-name (e/lam-type then))) "x has the Option's element type")))
  (testing "predicates"
    (is (= "Option.isSome" (head-name (elab-body '[[o (Option Nat)]] '(some? o)))))
    (is (= "Option.isNone" (head-name (elab-body '[[o (Option Nat)]] '(nil? o)))))
    (is (= "List.isEmpty" (head-name (elab-body '[[xs (List Nat)]] '(empty? xs)))))
    (is (= "Bool.not" (head-name (elab-body '[[p Bool]] '(not p))))))
  (testing "(or o d) is Option.getD"
    (is (= "Option.getD" (head-name (elab-body '[[o (Option Nat)]] '(or o 0)))))))

(deftest if-let-where-truthiness-differs
  (doseq [t '[Bool (Option Nat) (List Nat) Unit]]
    (is (= :truthiness-differs (reason [['o (list 'Option t)]] '(if-let [x o] 1 2))) (pr-str t)))
  (testing "a type variable may run as nil"
    (is (= :truthiness-differs (reason '[[α Type] [o (Option α)]] '(if-let [x o] 1 2)))))
  (testing "a structure whose one relevant field is an Option runs as that Option"
    (is (= :truthiness-differs
           (reason '[[o (Option (Subtype (lam [y (Option Nat)] (Eq (Option Nat) y y))))]]
                   '(if-let [x o] 1 2)))))
  (testing "a structure whose one relevant field is a Nat runs as a Nat"
    (is (= :accepted
           (reason '[[o (Option (Subtype (lam [y Nat] (Eq Nat y y))))]] '(if-let [x o] 1 2))))))

(deftest refusals
  (is (= :not-optional (reason '[[a Nat]] '(if-some [x a] x 0))))
  (is (= :not-optional (reason '[[a Nat]] '(some? a))))
  (is (= :not-optional (reason '[[xs (List Nat)]] '(nil? xs))))
  (is (= :seq-value (reason '[[xs (List Nat)]] '(seq xs))))
  (is (= :not-a-list (reason '[[s String]] '(empty? s))))
  (is (= :non-bool-test (reason '[[n Nat]] '(if n 1 2)))))
