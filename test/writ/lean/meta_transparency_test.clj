(ns writ.lean.meta-transparency-test
  "Closed comparisons at a restricted transparency (Lean's isDefEq under
  withReducible) never unfold a semireducible definition; each mode
  unfolds what Lean's mode unfolds; implicit arguments are compared at
  .implicit; numerals by value; unification hints, Init's and declared
  ones.  The definitions Ansatz elaborates (a/defn, a/unif-hint) are built
  here as terms; the simp tests run in a session (Ansatz's setup fixture)
  with mt-in-range and the theorem mt_Int_lt.

  Ported from Ansatz's test/ansatz/meta_transparency_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as cs]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]))

(defn- setup [f]
  (binding [a/*verbose* false]
    (a/defn mt-in-range [i :- Int] Bool (<= i 9223372036854775807))
    (a/theorem mt_Int_lt [x :- Int, y :- Int] (= Prop (Int.lt x y) (< x y)) (rfl))
    (f)))

(use-fixtures :once cs/isolated-session setup)

(def ^:private l0 lvl/zero)
(def ^:private prop (e/sort' l0))
(defn- c [s] (e/const' (name/from-string s) []))
(defn- nat [n] (e/app* (e/const' (name/from-string "OfNat.ofNat") [l0]) (c "Nat") (e/lit-nat n)
                       (e/app (c "instOfNatNat") (e/lit-nat n))))
(defn- arrow [p q] (e/forall' "h" p q :default))
(defn- nat-binop [cls inst x y]
  (e/app* (e/const' (name/from-string cls) [l0 l0 l0]) (c "Nat") (c "Nat") (c "Nat")
          (e/app* (e/const' (name/from-string inst) [l0]) (c "Nat") (c (case cls "HSub.hSub" "instSubNat" "HAdd.hAdd" "instAddNat")))
          x y))
(defn- sub [x y] (nat-binop "HSub.hSub" "instHSub" x y))
(defn- add [x y] (nat-binop "HAdd.hAdd" "instHAdd" x y))
(defn- id-of
  ([ty x] (id-of (lvl/succ l0) ty x))
  ([u ty x] (e/app* (e/const' (name/from-string "id") [u]) ty x)))
(defn- eq-nat [x y] (e/app* (e/const' (name/from-string "Eq") [(lvl/succ l0)]) (c "Nat") x y))
(defn- eq-prop [x y] (e/app* (e/const' (name/from-string "Eq") [(lvl/succ l0)]) prop x y))
(def ^:private nat2 (e/app* (e/const' (name/from-string "Prod") [l0 l0]) (c "Nat") (c "Nat")))
(defn- pair [x y] (e/app* (e/const' (name/from-string "Prod.mk") [l0 l0]) (c "Nat") (c "Nat") x y))

(defn- add-def [environment n type value hints]
  (env/check-constant environment (env/mk-def (name/from-string n) [] type value :hints hints)))

(def ^:private base-env
  "Init with mt-succ (n + 1) and the definitions of Ansatz's
  test/lean/unification_hints.lean: uhNot (semireducible), the abbrev
  uhNot', and uhFst."
  (delay
    (-> @test-env/env
        (add-def "mt-succ" (arrow (c "Nat") (c "Nat")) (e/lam "n" (c "Nat") (add (e/bvar 0) (nat 1)) :default) {:regular 2})
        (add-def "uhNot" (arrow prop prop) (e/lam "p" prop (arrow (e/bvar 0) (c "False")) :default) {:regular 1})
        (add-def "uhNot'" (arrow prop prop) (e/lam "p" prop (e/app (c "uhNot") (e/bvar 0)) :default) :abbrev)
        (meta/set-reducible (name/from-string "uhNot'"))
        (add-def "uhFst" (arrow nat2 (c "Nat"))
                 (e/lam "p" nat2 (e/app* (e/const' (name/from-string "Prod.fst") [l0 l0]) (c "Nat") (c "Nat") (e/bvar 0)) :default)
                 {:regular 1}))))

(defn- defeq-at
  ([mode x y] (defeq-at @base-env mode x y))
  ([environment mode x y]
   (some? (binding [meta/*transparency* mode]
            (meta/is-def-eq meta/empty-context (tc/mk-tc-state environment) x y)))))

(deftest closed-comparison-respects-transparency
  (let [lhs (e/app (c "mt-succ") (nat 1))]
    (testing "default transparency unfolds a definition"
      (is (defeq-at :default lhs (nat 2))))
    (testing "reducible transparency does not unfold a semireducible definition"
      (is (not (defeq-at :reducible lhs (nat 2))))
      (is (not (defeq-at :instances lhs (nat 2)))))
    (testing "literal arithmetic needs no unfolding (Lean's reduceNat? and isDefEqOffsetNat)"
      (is (defeq-at :reducible (add (nat 1) (nat 1)) (e/app* (c "Nat.add") (nat 1) (nat 1)))))
    (testing "Nat offsets need no unfolding (Lean's isDefEqOffsetNat)"
      (is (defeq-at :reducible (e/app (c "Nat.succ") (nat 4)) (nat 5))))))

(deftest an-env-without-statuses-is-not-unrestricted
  (let [lhs (e/app (c "mt-succ") (nat 1))
        bare (env/with-extension @base-env :reducibility-status {})]
    (is (not (defeq-at bare :reducible lhs (nat 2))))
    (is (defeq-at bare :default lhs (nat 2)))
    (testing "a legacy store (no statuses exported) keeps the kernel's unrestricted comparison"
      (is (defeq-at (env/with-extension bare :reducibility-legacy true) :reducible lhs (nat 2))))))

(def ^:private n-id 9201)

(defn- defeq-with-n
  "x =?= y at mode in a context with n : Nat (fvar n-id)."
  ([mode x y] (defeq-with-n @base-env mode x y))
  ([environment mode x y]
   (let [st (tc/attach-lctx (tc/mk-tc-state environment) {n-id {:tag :local :id n-id :name "n" :type (c "Nat")}})]
     (some? (binding [meta/*transparency* mode]
              (meta/is-def-eq meta/empty-context st x y))))))

(defn- run-simp
  "Prove `prop` over `params` with `tactics` in the session: :proved, or the
  exception's class.  (Ansatz runs it on a 4 MB thread stack to catch a
  StackOverflowError; Chez grows its stack, so here it runs in place.)"
  [params prop tactics]
  (try (binding [a/*verbose* false]
         (a/prove-theorem (gensym "mt-fact") params prop tactics))
       :proved
       (catch Throwable x (class x))))

(deftest simp-does-not-unfold-when-comparing
  (testing "simp's equal-branches check on `if k = 0 then mt-in-range ↑(k + 1) else mt-in-range ↑k`"
    ;; with the kernel's unrestricted defeq this overflowed a 4 MB stack; it now fails at once,
    ;; and simp ends with the goal open (a proof-incomplete error, not a StackOverflowError)
    (is (= clojure.lang.ExceptionInfo
           (run-simp '[k :- Nat]
                     '(= Bool (if (= k 0) (mt-in-range (Int.ofNat (+ k 1))) (mt-in-range (Int.ofNat k))) true)
                     '[(simp)])))))

(deftest each-mode-unfolds-what-lean-unfolds
  (let [n (e/fvar n-id)]
    (testing "n - 3 =?= Nat.sub n 3: Nat.sub and instHSub are instance-reducible"
      (is (not (defeq-with-n :reducible (sub n (nat 3)) (e/app* (c "Nat.sub") n (nat 3)))))
      (is (defeq-with-n :instances (sub n (nat 3)) (e/app* (c "Nat.sub") n (nat 3))))
      (is (defeq-with-n :default (sub n (nat 3)) (e/app* (c "Nat.sub") n (nat 3)))))
    (testing "id 0 =?= 0: id is implicit-reducible"
      (is (not (defeq-at :reducible (id-of (c "Nat") (nat 0)) (nat 0))))
      (is (not (defeq-at :instances (id-of (c "Nat") (nat 0)) (nat 0))))
      (is (defeq-at :implicit (id-of (c "Nat") (nat 0)) (nat 0))))
    (testing "n - 65536 + 65536 =?= n fails at once at reducible and instances transparency"
      (is (not (defeq-with-n :reducible (add (sub n (nat 65536)) (nat 65536)) n)))
      (is (not (defeq-with-n :instances (add (sub n (nat 65536)) (nat 65536)) n))))))

(deftest implicit-arguments-are-compared-at-implicit-transparency
  (let [list-nil (fn [ty] (e/app (e/const' (name/from-string "List.nil") [l0]) ty))
        pair (fn [x y] (e/app* (e/const' (name/from-string "Prod.mk") [l0 l0]) (c "Nat") (c "Nat") x y))]
    (testing "@List.nil (id Nat) =?= @List.nil Nat: the type is an implicit argument"
      (is (defeq-at :reducible (list-nil (id-of (lvl/succ (lvl/succ l0)) (e/sort' (lvl/succ l0)) (c "Nat")))
            (list-nil (c "Nat")))))
    (testing "(id 0, 1) =?= (0, 1): the component is an explicit argument"
      (is (not (defeq-at :reducible (pair (id-of (c "Nat") (nat 0)) (nat 1)) (pair (nat 0) (nat 1))))))))

(deftest numerals-are-compared-by-value-at-every-subterm
  (let [n (e/fvar n-id)
        one-list (fn [x] (e/app* (e/const' (name/from-string "List.cons") [l0]) (c "Nat") x
                                 (e/app (e/const' (name/from-string "List.nil") [l0]) (c "Nat"))))]
    (testing "[OfNat.ofNat Nat 5 _] =?= [5]"
      (is (defeq-at :reducible (one-list (nat 5)) (one-list (e/lit-nat 5)))))
    (testing "[n + 2] =?= [Nat.succ (n + 1)]"
      (is (defeq-with-n :reducible (one-list (add n (nat 2))) (one-list (e/app (c "Nat.succ") (add n (nat 1)))))))
    (testing "[n + 2] =?= [n + 3] is refused"
      (is (not (defeq-with-n :reducible (one-list (add n (nat 2))) (one-list (add n (nat 3)))))))))

(deftest an-assignment-compares-types-at-instances-for-an-instance
  ;; Lean v4.36.0 ExprDefEq.lean checkTypesAndAssign: `decide_eq_true_eq`'s `[Decidable p]`, with
  ;; `p := Int.lt x 100`, takes `Int.decLt x 100 : Decidable (x < 100)`; LT.lt unfolds through
  ;; its instance at `.instances` (test/lean/transparency_modes.lean)
  (is (= :proved
         (run-simp '[x :- Int, h :- (= Bool (Decidable.decide (Int.lt x 100) (Int.decLt x 100)) true)]
                   '(< x 100) '[(simp [mt_Int_lt] at h) (exact h)]))))

(deftest not-unifies-with-its-arrow-through-inits-hint
  (let [n (e/fvar n-id)
        eq0 (eq-nat n (nat 0))
        arr (fn [p] (arrow p (c "False")))
        neg (fn [p] (e/app (c "Not") p))
        ne0 (e/app* (e/const' (name/from-string "Ne") [(lvl/succ l0)]) (c "Nat") n (nat 0))
        and-true (fn [p] (e/app* (c "And") p (c "True")))]
    (doseq [mode [:reducible :instances]]
      (testing (str mode " ¬(n = 0) =?= (n = 0 → False), both ways")
        (is (defeq-with-n mode (neg eq0) (arr eq0)))
        (is (defeq-with-n mode (arr eq0) (neg eq0))))
      (testing (str mode " n ≠ 0 =?= (n = 0 → False): Ne is reducible, then the hint")
        (is (defeq-with-n mode ne0 (arr eq0))))
      (testing (str mode " below a head")
        (is (defeq-with-n mode (and-true (neg eq0)) (and-true (arr eq0)))))
      (testing (str mode " the hint does not equate ¬(n = 0) with n = 0 → True")
        (is (not (defeq-with-n mode (neg eq0) (arrow eq0 (c "True")))))))
    (testing "with a metavariable: ?p → False =?= ¬(n = 0) assigns ?p := n = 0"
      (let [st (tc/attach-lctx (tc/mk-tc-state @base-env) {n-id {:tag :local :id n-id :name "n" :type (c "Nat")}})
            mid 9301
            mctx (meta/add-expr-mvar-decl meta/empty-context mid prop (:lctx st))
            mctx' (binding [meta/*transparency* :reducible]
                    (meta/is-def-eq mctx st (arr (e/mvar mid)) (neg eq0)))]
        (is (some? mctx'))
        (is (= eq0 (meta/zonk-expr mctx' (e/mvar mid))))))))

;; --- unification hints (Lean v4.36.0 Meta/UnificationHint.lean) ------------------------------

(def ^:private init-hint "hint._@.Init.Hints.1215944719._hygCtx._hyg.3")

(defn- hint-names [environment]
  (letfn [(values [node] (concat (:values node) (mapcat values (vals (:children node)))))]
    (mapv (comp str :name) (values (:tree (env/get-extension environment :unification-hints))))))

(defn- add-hint
  "Lean's unif_hint: the definition n : type := value, entered by
  meta/add-unification-hint (which validates it)."
  [environment n type value]
  (-> environment
      (add-def n type value {:regular 10})
      (meta/add-unification-hint (name/from-string n))))

;; unif_hint uhNotHint (p : Prop) where ⊢ uhNot p =?= p → False
(def ^:private uh-not-hint
  [(arrow prop prop)
   (e/lam "p" prop (eq-prop (e/app (c "uhNot") (e/bvar 0)) (arrow (e/bvar 0) (c "False"))) :default)])

;; unif_hint uhFstHint (p : Nat × Nat) (x y : Nat) where p =?= (x, y) ⊢ uhFst p =?= x
(def ^:private uh-fst-hint
  [(e/forall' "p" nat2 (e/forall' "x" (c "Nat") (e/forall' "y" (c "Nat") prop :default) :default) :default)
   (e/lam "p" nat2
          (e/lam "x" (c "Nat")
                 (e/lam "y" (c "Nat")
                        (arrow (e/app* (e/const' (name/from-string "Eq") [(lvl/succ l0)]) nat2 (e/bvar 2) (pair (e/bvar 1) (e/bvar 0)))
                               (eq-nat (e/app (c "uhFst") (e/bvar 3)) (e/bvar 2)))
                        :default)
                 :default)
          :default)])

(deftest inits-hint-comes-from-the-environment
  (let [environment @base-env]
    (is (some? (env/lookup environment (name/from-string init-hint))))
    (is (some #{init-hint} (hint-names environment)))
    (is (nil? (env/get-extension environment :unification-hints-legacy)))
    (testing "¬(1 = 1) =?= (1 = 1 → False) at reducible, both ways"
      (let [p (eq-nat (nat 1) (nat 1))]
        (is (defeq-at :reducible (e/app (c "Not") p) (arrow p (c "False"))))
        (is (defeq-at :reducible (arrow p (c "False")) (e/app (c "Not") p)))))))

(deftest a-legacy-corpus-gets-inits-hint-from-code
  (let [base (env/with-extension @base-env :unification-hints nil)
        legacy (meta/with-legacy-init-hint base)]
    (is (empty? (hint-names base)))
    (is (true? (env/get-extension legacy :unification-hints-legacy)))
    (is (= [init-hint] (hint-names legacy)))
    (let [p (eq-nat (nat 1) (nat 1))]
      (is (some? (binding [meta/*transparency* :reducible]
                   (meta/is-def-eq meta/empty-context (tc/mk-tc-state legacy) (e/app (c "Not") p) (arrow p (c "False")))))))))

(deftest unif-hint-command
  (let [p (eq-nat (nat 1) (nat 1))
        [ty v] uh-not-hint
        hinted (add-hint @base-env "uhNotHint" ty v)]
    (testing "without the hint .reducible does not unfold uhNot"
      (is (not (defeq-at :reducible (e/app (c "uhNot") p) (arrow p (c "False"))))))
    (is (some #{"uhNotHint"} (hint-names hinted)))
    (testing "the hint, either side"
      (is (defeq-at hinted :reducible (e/app (c "uhNot") p) (arrow p (c "False"))))
      (is (defeq-at hinted :reducible (arrow p (c "False")) (e/app (c "uhNot") p))))
    (testing "through the reducible uhNot'"
      (is (defeq-at hinted :reducible (e/app (c "uhNot'") p) (arrow p (c "False")))))
    (testing "getMatch keys the query after reduceDT: uhNot' p is keyed as uhNot p"
      (is (= ["uhNotHint"] (mapv (comp str :name) (meta/hint-candidates hinted (e/app (c "uhNot'") p)))))
      (is (empty? (meta/hint-candidates hinted (c "True")))))
    (testing "the pattern decides: not p → True"
      (is (not (defeq-at hinted :reducible (e/app (c "uhNot") p) (arrow p (c "True"))))))
    (testing "with a metavariable (the Meta unifier): ?q → False =?= uhNot' (1 = 1)"
      (let [mid 9401
            mctx (meta/add-expr-mvar-decl meta/empty-context mid prop {})
            mctx' (binding [meta/*transparency* :reducible]
                    (meta/is-def-eq mctx (tc/mk-tc-state hinted) (arrow (e/mvar mid) (c "False")) (e/app (c "uhNot'") p)))]
        (is (some? mctx'))
        (is (= p (meta/zonk-expr mctx' (e/mvar mid)))))))
  (testing "constraints are unified after the pattern"
    (let [[ty v] uh-fst-hint
          hinted (add-hint @base-env "uhFstHint" ty v)]
      (is (defeq-at hinted :reducible (e/app (c "uhFst") (pair (nat 3) (nat 4))) (nat 3)))
      (is (not (defeq-at hinted :reducible (e/app (c "uhFst") (pair (nat 3) (nat 4))) (nat 4))))))
  (testing "a hint is validated when it is declared (Lean validateHint)"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"invalid unification hint, failed to unify pattern"
                          (add-hint @base-env "uhBadHint" (arrow prop prop)
                                    (e/lam "p" prop (eq-prop (e/app (c "uhNot") (e/bvar 0)) (arrow (e/bvar 0) (c "True")))
                                           :default))))))
