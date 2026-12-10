(ns writ.lean.meta.kabstract-test
  "kabstract (Lean Meta/KAbstract.lean): every child of an expression is
  visited, occurrences are selected by position, and an excluded match
  rolls its metavariable assignments back; and rw through kabstract: under
  projections, at a local hypothesis, at selected occurrences, and at
  Lean's default (reducible) transparency.  The rw tests run in a session
  (Ansatz's fixture); the kabstract tests on Init with RewriteOut built
  directly.

  Ported from Ansatz's test/ansatz/rewrite_projection_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.test-env :as test-env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap l1 type0 nat pi]]
            [writ.lean.meta :as meta]
            [writ.lean.tc :as tc]
            [writ.lean.meta.kabstract :as ka]))

(def ^:private env*
  ;; structure RewriteOut where wv : Nat, ok : Bool
  (delay (s/define-inductive @test-env/env [] 0
           [["RewriteOut" type0 [["RewriteOut.mk" (pi [wv nat ok (c "Bool")] (c "RewriteOut"))]]]])))

(use-fixtures :once cs/isolated-session
  (fn [t]
    (binding [*ns* (the-ns 'writ.lean.meta.kabstract-test)
              a/*verbose* false]
      (a/structure RewriteOut [] (wv Nat) (ok Bool))
      (a/structure RewriteNested [] (out RewriteOut))
      (a/defn rewrite-out-f [n :- Nat] RewriteOut (RewriteOut.mk n true))
      (t))))

(defn- verified? [nm]
  (let [ci (env/lookup (a/env) (name/from-string nm))]
    (and ci (env/verifies? (a/env) (:type ci) (:value ci)))))

(deftest rewrite-under-projections
  (a/theorem rewrite_function_projection [n :- Nat,
                                          h :- (= (rewrite-out-f n) (RewriteOut.mk 0 false))]
             (= (:wv (rewrite-out-f n)) 0)
             (rw [h]))
  (a/theorem rewrite_projection [x :- RewriteOut, h :- (= x (RewriteOut.mk 0 false))]
             (= (:wv x) 0)
             (rw [h]))
  (a/theorem rewrite_nested_projection [x :- RewriteNested,
                                        h :- (= x (RewriteNested.mk (RewriteOut.mk 0 false)))]
             (= (:wv (:out x)) 0)
             (rw [h]))
  (a/theorem rewrite_projection_local [x :- RewriteOut,
                                       h :- (= x (RewriteOut.mk 0 false)),
                                       hx :- (= (:wv x) 7)]
             (= 0 7)
             (rw [h] at hx)
             (exact hx))
  (a/theorem rewrite_function_projection_local [n :- Nat,
                                                h :- (= (rewrite-out-f n) (RewriteOut.mk 0 false)),
                                                hx :- (= (:wv (rewrite-out-f n)) 7)]
             (= 0 7)
             (rw [h] at hx)
             (exact hx))
  (doseq [nm ["rewrite_function_projection_local" "rewrite_function_projection" "rewrite_projection" "rewrite_nested_projection" "rewrite_projection_local"]]
    (is (verified? nm))))

(deftest rewrite-missing-pattern-fails
  (is (thrown-with-msg? clojure.lang.ExceptionInfo
                        #"Tactic `rewrite` failed: Did not find an occurrence of the pattern"
                        (a/theorem rewrite_missing [x :- RewriteOut,
                                                    h :- (= x (RewriteOut.mk 0 false))]
                                   (= Nat 0 0)
                                   (rw [h]))))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo
                        #"Did not find an occurrence of the pattern"
                        (a/theorem rewrite_missing_local [x :- RewriteOut,
                                                          h :- (= x (RewriteOut.mk 0 false)),
                                                          hx :- (= Nat 0 0)]
                                   (= Nat 0 0)
                                   (rw [h] at hx))))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo
                        #"Did not find an occurrence of the pattern"
                        (a/theorem rewrite_missing_quantified
                                   [h :- (forall [n :- Nat] (= (Nat.succ n) n))]
                                   (= Nat 0 0)
                                   (rw [h])))))

(deftest abstraction-traverses-all-expression-children
  (let [st (tc/mk-tc-state @env*)
        p (e/lit-nat 9)
        succ (c "Nat.succ")
        add (c "Nat.add")
        ctor (c "RewriteOut.mk")
        flag (c "Bool.true")
        x (n "x")
        eq (fn [a b] (ap (c "Eq" l1) nat a b))
        cases [[(e/proj (n "RewriteOut") 0 (ap ctor p flag))
                (e/proj (n "RewriteOut") 0 (ap ctor (e/bvar 0) flag))]
               [(e/mdata {} (e/app succ p)) (e/mdata {} (e/app succ (e/bvar 0)))]
               [(e/let' x nat p (e/app succ (e/bvar 0)))
                (e/let' x nat (e/bvar 0) (e/app succ (e/bvar 0)))]
               [(e/lam x nat p :default) (e/lam x nat (e/bvar 1) :default)]
               [(e/forall' x nat (eq p (e/bvar 0)) :default)
                (e/forall' x nat (eq (e/bvar 1) (e/bvar 0)) :default)]]]
    (doseq [[input expected] cases]
      (is (= expected (ka/kabstract st input p))))
    (let [pair (ap add p p)]
      (is (= (ap add p (e/bvar 0)) (ka/kabstract st pair p {:occs {:pos [2]}})))
      (is (= (ap add (e/bvar 0) p) (ka/kabstract st pair p {:occs {:neg [2]}}))))))

(deftest excluded-occurrence-rolls-back-metavariables
  (let [st (tc/mk-tc-state @env*)
        succ (c "Nat.succ")
        mctx (atom (meta/add-expr-mvar-decl meta/empty-context 100 nat {}))
        input (ap (c "Nat.add") (e/app succ (e/lit-nat 1)) (e/app succ (e/lit-nat 2)))
        output (ka/kabstract st input (e/app succ (e/mvar 100)) {:mctx mctx :occs {:pos [2]}})]
    (is (= (ap (c "Nat.add") (e/app succ (e/lit-nat 1)) (e/bvar 0)) output))
    (is (= (e/lit-nat 2) (meta/expr-assignment @mctx 100)))))

(deftest rewrite-selected-occurrences
  (a/theorem rewrite_second_occurrence [n :- Nat, m :- Nat, h :- (= n m), hm :- (= n m)]
             (= n n)
             (rewrite {:occs {:pos [2]}} [h])
             (exact hm))
  (is (verified? "rewrite_second_occurrence")))

(deftest mismatching-subterm-does-not-block-later-match
  (let [st (tc/mk-tc-state @env*)
        succ (c "Nat.succ")
        first-term (e/app succ (e/lit-nat 1))
        pattern (e/app succ (e/lit-nat 2))]
    (is (= (ap (c "Nat.add") first-term (e/bvar 0))
           (ka/kabstract st (ap (c "Nat.add") first-term pattern) pattern)))))

(deftest rewrite-selected-occurrences-at-local
  (a/theorem rewrite_second_occurrence_local [n :- Nat, m :- Nat, h :- (= n m),
                                              hx :- (= n n)]
             (= n m)
             (rewrite {:occs {:pos [2]}} [h] at hx)
             (exact hx))
  (is (verified? "rewrite_second_occurrence_local")))

(deftest rewrite-rejects-unsupported-configuration
  (doseq [tactic '[(rw {:transparency :reducible} [h])
                   (rw {:transparency :instances} [h])
                   (rw {:instances true} [h])
                   (rw {:transparency :default} [h] at *)]]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo
                          #"rewrite: unsupported configuration option"
                          (a/prove-theorem 'rewrite_unsupported_configuration
                                           '[n :- Nat, m :- Nat, h :- (= n m)]
                                           '(= n m) [tactic])))))

(deftest rewrite-default-keeps-ordinary-definitions-opaque
  ;; Lean Rewrite.Config defaults to .reducible: kabstract does not unfold the semireducible
  ;; hidden-id, so the pattern f (hidden-id n) has no instance in f n (as in Lean).
  (a/defn hidden-id [n :- Nat] Nat n)
  (is (thrown-with-msg? clojure.lang.ExceptionInfo
                        #"Did not find an occurrence of the pattern"
                        (a/theorem hidden_match
                                   [f :- (=> Nat Nat), n :- Nat,
                                    h :- (= (f (hidden-id n)) 7)]
                                   (= (f n) 7)
                                   (rw [h])))))
