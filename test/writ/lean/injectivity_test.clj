(ns writ.lean.injectivity-test
  "Constructor injectivity theorems (Lean Meta/Injective.lean) over Lean's
  Init.  Lean parity: Ansatz's test/lean-parity/dsl/injectivity.lean
  (observed with Lean v4.36.0).  Ansatz declares the inductives through
  its elaborator and states the expected types in surface syntax; here
  both are kernel terms, and the theorems that use them are proved by
  tactics in that env (prove-theorem with {:env}).

  Ported from Ansatz's test/ansatz/injectivity_test.clj (Apache 2.0).  See
  NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.attrs :as attrs]
            [writ.lean.core :as a]
            [writ.lean.test-env :as test-env]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap l1 prop type0 nat pi fun]]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.tc :as tc]
            [writ.lean.meta.constructions.injective :as injective]))

(def ^:private bool (c "Bool"))
(defn- eq1 [t a b] (ap (c "Eq" l1) t a b))
(defn- heq1 [t a u b] (ap (c "HEq" l1) t a u b))
(defn- and* [a b] (ap (c "And") a b))
(defn- lt [a b] (ap (c "LT.lt" lvl/zero) nat (c "instLTNat") a b))
(defn- succ [x] (e/app (c "Nat.succ") x))
(defn- fin [x] (e/app (c "Fin") x))

(defn- fixture-env
  "Ansatz's fixture: InjT, InjPos (a structure with a proof field), InjS, InjOnly (only a proof
  field, so a Prop) and the indexed family InjV, each with its constructions and
  mk-injective-theorems, C.injEq a simp lemma (the front end's derive-injectivity!)."
  [env]
  (let [injt (c "InjT") injpos (c "InjPos") injs (c "InjS") injonly (c "InjOnly")
        injv (fn [a k] (ap (c "InjV") a k))
        ;; as the front end's derive-injectivity!: C.injEq is registered as a simp lemma
        add (fn [env lps np types]
              (let [env' (injective/mk-injective-theorems (s/define-inductive env lps np types) (str (ffirst types)))
                    ctors (:ctors (s/lookup env' (str (ffirst types))))]
                (first (attrs/import-attr-tuples
                        env' (vec (for [k ctors :when (env/lookup env' (name/mk-str k "injEq"))]
                                    ["simp" (str k ".injEq") nil 1000]))
                        {}))))]
    (-> env
        (add [] 0 [["InjT" type0 [["InjT.a" (pi [x nat y bool] injt)] ["InjT.b" injt]]]])
        (add [] 0 [["InjPos" type0 [["InjPos.mk" (pi [n nat h (lt (e/lit-nat 0) n)] injpos)]]]])
        (add [] 0 [["InjS" type0 [["InjS.mk" (pi [n nat f (fin n)] injs)]]]])
        (add [] 0 [["InjOnly" prop [["InjOnly.mk" (pi [h (c "True")] injonly)]]]])
        (add [] 1 [["InjV" (pi [α type0 k nat] type0)
                    [["InjV.nil" (pi [^:implicit α type0] (injv α (e/lit-nat 0)))]
                     ["InjV.cons" (pi [^:implicit α type0 n nat x α xs (injv α n)] (injv α (succ n)))]]]]))))

(def ^:private env* (delay (fixture-env @test-env/env)))

(defn- ci [s] (s/lookup @env* s))
(defn- defeq? [actual expected] (tc/is-def-eq (tc/mk-tc-state @env*) actual expected))

(deftest inj-and-inj-eq-shapes
  (let [injt (c "InjT") a #(ap (c "InjT.a") %1 %2)]
    (testing "T.a: an implication with implicit binders, and an equation of propositions"
      (is (defeq? (:type (ci "InjT.a.inj"))
                  (pi [x nat y bool x1 nat y1 bool h (eq1 injt (a x y) (a x1 y1))]
                      (and* (eq1 nat x x1) (eq1 bool y y1)))))
      (is (= [:implicit :implicit :implicit :implicit :default] (s/binder-infos (:type (ci "InjT.a.inj")))))
      (is (defeq? (:type (ci "InjT.a.injEq"))
                  (pi [x nat y bool x1 nat y1 bool]
                      (eq1 prop (eq1 injt (a x y) (a x1 y1)) (and* (eq1 nat x x1) (eq1 bool y y1))))))
      (is (= [:default :default :default :default] (s/binder-infos (:type (ci "InjT.a.injEq")))))))
  (testing "a fixed index is shared; the remaining fields are equated"
    (let [injv (fn [a k] (ap (c "InjV") a k))
          cons (fn [a k x xs] (ap (c "InjV.cons") a k x xs))]
      (is (defeq? (:type (ci "InjV.cons.injEq"))
                  (pi [α type0 n nat x α xs (injv α n) x1 α xs1 (injv α n)]
                      (eq1 prop (eq1 (injv α (succ n)) (cons α n x xs) (cons α n x1 xs1))
                           (and* (eq1 α x x1) (eq1 (injv α n) xs xs1))))))))
  (testing "a proof field contributes no equation"
    (let [mk #(ap (c "InjPos.mk") %1 %2)]
      (is (defeq? (:type (ci "InjPos.mk.injEq"))
                  (pi [n nat h (lt (e/lit-nat 0) n) n1 nat h1 (lt (e/lit-nat 0) n1)]
                      (eq1 prop (eq1 (c "InjPos") (mk n h) (mk n1 h1)) (eq1 nat n n1)))))))
  (testing "a field whose type differs gets HEq"
    (let [mk #(ap (c "InjS.mk") %1 %2)]
      (is (defeq? (:type (ci "InjS.mk.injEq"))
                  (pi [n nat f (fin n) n1 nat f1 (fin n1)]
                      (eq1 prop (eq1 (c "InjS") (mk n f) (mk n1 f1))
                           (and* (eq1 nat n n1) (heq1 (fin n) f (fin n1) f1))))))))
  (testing "only proof fields: no injectivity theorems; nullary constructors neither"
    (is (nil? (ci "InjOnly.mk.inj")))
    (is (nil? (ci "InjT.b.inj")))))

(deftest theorems-are-kernel-checked
  (doseq [s ["InjT.a.inj" "InjT.a.injEq" "InjV.cons.inj" "InjV.cons.injEq" "InjPos.mk.inj" "InjPos.mk.injEq"
             "InjS.mk.inj" "InjS.mk.injEq"]]
    (is (env/thm? (ci s)) s)
    (is (env/verifies? @env* (:type (ci s)) (:value (ci s))) s))
  (is (contains? (env/get-extension @env* :simp-lemmas #{}) "InjT.a.injEq"))
  (is (not (contains? (env/get-extension @env* :simp-lemmas #{}) "InjT.a.inj")))
  (testing "inj-t-uses-inj: (InjT.a.inj h).1 proves x = y"
    (let [env' (a/prove-theorem 'inj-t-uses-inj '[x :- Nat, y :- Nat, b :- Bool, c :- Bool,
                                                  h :- (= InjT (InjT.a x b) (InjT.a y c))]
                                '(= Nat x y)
                                '[(exact (And.left (InjT.a.inj h)))]
                                {:env @env*})]
      (is (some? (env/lookup env' (n "inj-t-uses-inj")))))))

(deftest inj-eq-rewrites-in-simp
  (let [env' (a/prove-theorem 'inj-t-simp '[x :- Nat, y :- Nat, b :- Bool, c :- Bool,
                                            h :- (= InjT (InjT.a x b) (InjT.a y c))]
                              '(= Nat x y)
                              '[(simp at h) (exact (And.left h))]
                              {:env @env*})]
    (is (some? (env/lookup env' (n "inj-t-simp"))) "Lean: simp at h; exact h.1")))

(deftest opt-param-defaults-do-not-fix-fields
  (testing "Lean elimOptParam: i : optParam Nat n is a Nat; only i is shared, n is equated"
    (let [injd #(e/app (c "InjD") %)
          mk #(ap (c "InjD.mk") %1 %2)
          out (-> (s/define-inductive @env* [] 0
                    [["InjD" (pi [k nat] type0)
                      [["InjD.mk" (pi [n nat i (ap (c "optParam" l1) nat n)] (injd (succ i)))]]]])
                  (injective/mk-injective-theorems "InjD"))]
      (is (tc/is-def-eq (tc/mk-tc-state out) (:type (s/lookup out "InjD.mk.injEq"))
                        (pi [n nat i nat n1 nat]
                            (eq1 prop (eq1 (injd (succ i)) (mk n i) (mk n1 i)) (eq1 nat n n1))))))))

(deftest absences-and-guards
  (testing "nullary and proof-only constructors have neither theorem"
    (doseq [s ["InjT.b.inj" "InjT.b.injEq" "InjOnly.mk.inj" "InjOnly.mk.injEq"]]
      (is (nil? (ci s)) s)))
  (testing "an inductive predicate has none"
    (let [out (-> (s/define-inductive @env* [] 0 [["InjPred" prop [["InjPred.mk" (pi [n nat] (c "InjPred"))]]]])
                  (injective/mk-injective-theorems "InjPred"))]
      (is (nil? (s/lookup out "InjPred.mk.inj"))))))

(deftest a-failure-is-an-exception
  ;; Ansatz's derive-injectivity! turns this into a failed declaration; the construction
  ;; itself throws and returns no partial environment
  (let [base (env/check-constant @env* (env/mk-axiom (n "InjC.b.injEq") [] (c "True")))
        out (s/define-inductive base [] 0 [["InjC" type0 [["InjC.a" (pi [x nat] (c "InjC"))]
                                                         ["InjC.b" (pi [y nat] (c "InjC"))]]]])]
    (is (thrown? Exception (injective/mk-injective-theorems out "InjC")))))
