(ns writ.lean.indexed-inductive-test
  "Indexed inductive families (Vec, Fin, ...) elaborated and admitted by the
  kernel.  Where Ansatz re-checks the generated recursor against its bundle
  checker, these tests give the generated records to the kernel's exported
  group check (writ.kernel.inductive/add-inductive), which regenerates the
  block from the empty Init env and compares every record.  The inductive
  predicates of Ansatz's test/ansatz/prop_inductive_conformance_test.clj and
  their Lean scripts are here too (prop-inductive-conformance).

  Ported from Ansatz's test/ansatz/indexed_inductive_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest testing is use-fixtures]]
            [writ.kernel.inductive :as kind]
            [writ.lean.conformance-support :as cs]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.eqns-support :as s]
            [writ.lean.expr :as e]
            [writ.lean.inductive :as ind]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]))

(use-fixtures :once s/with-init-session)

(defn- lookup [n] (env/lookup (s/env) (name/from-string n)))

(defn- ensure-tvec []
  (when-not (lookup "TVec")
    (ind/define-inductive (s/env) "TVec"
      '[alpha Type]
      [['nil [] [0]]
       ['cons ['a 'alpha 'n 'Nat 'tail '(TVec alpha n)] ['(+ n 1)]]]
      :indices '[n Nat])))

(defn- check-generated-recursor
  "The kernel's check of the block as an exported group, from base-env."
  [base-env ind-name ctor-names rec-name]
  (kind/add-inductive base-env {:kind :inductive-group
                                :types [(lookup ind-name)]
                                :ctors (mapv lookup ctor-names)
                                :recs [(lookup rec-name)]}))

(deftest prop-recursor-elimination-universes
  ;; Lean src/kernel/inductive.cpp, elim_only_at_universe_zero;
  ;; paired with test/lean/prop_recursor_elimination.lean.
  (let [saved (s/env)]
    (try
      (a/inductive ElimPair [] (mk [a Nat] [b Nat]))
      (a/inductive PairIndex [] :in Prop :indices [c ElimPair]
                   (mk [a Nat] [b Nat] :where [(ElimPair.mk a b)]))
      (a/inductive PairProofIndex [] :in Prop :indices [c ElimPair]
                   (mk [a Nat] [b Nat] [h (= a b)] :where [(ElimPair.mk a b)]))
      (a/inductive ConsIndex [] :in Prop :indices [c (List Nat)]
                   (mk [a Nat] [b (List Nat)] :where [(cons a b)]))
      (a/inductive TwoPairIndex [] :in Prop :indices [c ElimPair]
                   (left [a Nat] [b Nat] :where [(ElimPair.mk a b)])
                   (right [a Nat] [b Nat] :where [(ElimPair.mk a b)]))
      (a/inductive DirectIndex [] :in Prop :indices [a Nat b Nat]
                   (refl [a Nat] :where [a a]))
      (a/inductive DirectProofIndex [p (=> Nat Prop)] :in Prop :indices [a Nat]
                   (mk [a Nat] [h (p a)] :where [a]))
      (a/inductive ProofOnly [p Prop] :in Prop (mk [h p]))
      (a/inductive EmptyProp [] :in Prop)
      (a/inductive HiddenData [] :in Prop (mk [a Nat]))
      (doseq [[ind-name prop-only?]
              [["PairIndex" true] ["PairProofIndex" true] ["ConsIndex" true]
               ["TwoPairIndex" true] ["HiddenData" true]
               ["DirectIndex" false] ["DirectProofIndex" false]
               ["ProofOnly" false] ["EmptyProp" false]]]
        (testing ind-name
          (let [rec-ci (lookup (str ind-name ".rec"))
                after-params (nth (iterate e/forall-body (:type rec-ci)) (:num-params rec-ci))
                motive-type (e/forall-type after-params)
                motive-sort (loop [t motive-type]
                              (if (e/forall? t) (recur (e/forall-body t)) t))]
            (is (e/sort? motive-sort))
            (is (= (if prop-only? lvl/zero (lvl/param (name/from-string "u")))
                   (e/sort-level motive-sort)))
            (is (= (if prop-only? 0 1) (count (:level-params rec-ci)))))))
      (finally (reset! state/lean-env saved)))))

(def ^:private prop-defs
  ;; The inductive predicates of Ansatz's prop_inductive_conformance_test
  ;; (test/lean/prop_inductive_conformance.lean), ported here with its theorems.
  '[(writ.lean.core/inductive Mem [x Nat] :in Prop :indices [xs (List Nat)]
                              (head [t (List Nat)] :where [(cons x t)])
                              (tail [y Nat] [t (List Nat)] [h (Mem x t)] :where [(cons y t)]))
    (writ.lean.core/inductive All [p (=> Nat Prop)] :in Prop :indices [xs (List Nat)]
                              (nil :where [(nil)])
                              (cons [x Nat] [xs (List Nat)] [hx (p x)] [ht (All p xs)] :where [(cons x xs)]))
    (writ.lean.core/inductive Sorted [] :in Prop :indices [n Nat xs (List Nat)]
                              (nil [n Nat] :where [n (nil)])
                              (cons [n Nat] [x Nat] [xs (List Nat)] [hx (le n x)] [ht (Sorted x xs)] :where [n (cons x xs)]))
    (writ.lean.core/inductive Reach [r (=> Nat Nat Prop)] :in Prop :indices [x Nat z Nat]
                              (refl [x Nat] :where [x x])
                              (step [x Nat] [y Nat] [z Nat] [hxy (r x y)] [hyz (Reach r y z)] :where [x z]))])

(def ^:private prop-theorems
  '[[p01_mem_head [x :- Nat, xs :- (List Nat)]
     (Mem x (List.cons Nat x xs))
     [(constructor)]]
    [p02_mem_tail [x :- Nat, y :- Nat, xs :- (List Nat), h :- (Mem x xs)]
     (Mem x (List.cons Nat y xs))
     [(exact (Mem.tail x y xs h))]]
    [p03_mem_nil [x :- Nat, h :- (Mem x (List.nil Nat))]
     False
     [(cases h)]]
    [p04_all_nil [p :- (=> Nat Prop)]
     (All p (List.nil Nat))
     [(simp [All.nil])]]
    [p05_all_cons [p :- (=> Nat Prop), x :- Nat, xs :- (List Nat), hx :- (p x), ht :- (All p xs)]
     (All p (List.cons Nat x xs))
     [(constructor) (exact hx) (exact ht)]]
    [p06_all_head [p :- (=> Nat Prop), x :- Nat, xs :- (List Nat), h :- (All p (List.cons Nat x xs))]
     (p x)
     [(cases h) (assumption)]]
    [p07_all_tail [p :- (=> Nat Prop), x :- Nat, xs :- (List Nat), h :- (All p (List.cons Nat x xs))]
     (All p xs)
     [(cases h) (assumption)]]
    [p08_all_true [xs :- (List Nat)]
     (All (fn [x :- Nat] True) xs)
     [(induction xs) (constructor) (constructor) (trivial) (assumption)]]
    [p09_all_nonneg [xs :- (List Nat)]
     (All (fn [x :- Nat] (<= Nat 0 x)) xs)
     [(induction xs) (constructor) (constructor) (omega) (assumption)]]
    [p10_sorted_nil [n :- Nat]
     (Sorted n (List.nil Nat))
     [(constructor)]]
    [p11_sorted_single [n :- Nat, x :- Nat, h :- (<= n x)]
     (Sorted n (List.cons Nat x (List.nil Nat)))
     [(constructor) (exact h) (constructor)]]
    [p12_sorted_head [n :- Nat, x :- Nat, xs :- (List Nat), h :- (Sorted n (List.cons Nat x xs))]
     (<= n x)
     [(cases h) (assumption)]]
    [p13_reach_refl [r :- (=> Nat Nat Prop), x :- Nat]
     (Reach r x x)
     [(constructor)]]
    [p14_reach_one [r :- (=> Nat Nat Prop), x :- Nat, y :- Nat, h :- (r x y)]
     (Reach r x y)
     [(exact (Reach.step r x y y h (Reach.refl r y)))]]
    [p15_reach_eq [x :- Nat, y :- Nat, h :- (Reach (fn [a :- Nat, b :- Nat] (= a b)) x y)]
     (= x y)
     [(induction h) (rfl) (simp_all)]]])

(deftest prop-inductive-conformance
  ;; Ansatz's prop_inductive_conformance_test: the definitions are admitted and
  ;; every Lean script goes through (no known gaps in Ansatz).
  (cs/check-suite "prop/inductive"
                  (cs/run-suite 'writ.lean.indexed-inductive-test prop-defs prop-theorems)
                  {}))

;; --- Vec: length-indexed vector ---------------------------------------------------------

(deftest test-vec-definition
  (testing "Define Vec (alpha : Type) : Nat -> Type"
    (ensure-tvec)
    (is (some? (lookup "TVec")))
    (is (some? (lookup "TVec.nil")))
    (is (some? (lookup "TVec.cons")))
    (is (some? (lookup "TVec.rec")))))

(deftest test-vec-types
  (testing "Vec constructor types are correct"
    (ensure-tvec)
    ;; Vec.nil Nat : Vec Nat 0
    (let [st (tc/mk-tc-state (s/env))
          nat (e/const' (name/from-string "Nat") [])
          nil-nat (e/app (e/const' (name/from-string "TVec.nil") []) nat)
          ty-str (e/->string (tc/infer-type st nil-nat))]
      (is (str/includes? ty-str "TVec"))
      (is (str/includes? ty-str "0")))
    ;; Vec.cons Nat 42 0 nil : Vec Nat (0 + 1)
    (let [st (tc/mk-tc-state (s/env))
          nat (e/const' (name/from-string "Nat") [])
          nil-nat (e/app (e/const' (name/from-string "TVec.nil") []) nat)
          cons-term (e/app* (e/const' (name/from-string "TVec.cons") [])
                            nat (e/lit-nat 42) (e/lit-nat 0) nil-nat)
          ty-str (e/->string (tc/infer-type st cons-term))]
      (is (str/includes? ty-str "TVec"))
      (is (str/includes? ty-str "HAdd.hAdd") "return type has n+1 through class-operator elaboration"))))

(deftest test-vec-recursor-structure
  (testing "Vec.rec has correct structure (motive takes index + major)"
    (ensure-tvec)
    (let [rec-ci (lookup "TVec.rec")]
      (is (some? rec-ci))
      (is (= 1 (:num-params rec-ci)) "1 param (alpha)")
      (is (= 1 (:num-indices rec-ci)) "1 index (n)")
      (is (= 1 (:num-motives rec-ci)) "1 motive")
      (is (= 2 (:num-minors rec-ci)) "2 minors (nil, cons)"))
    (is (map? (check-generated-recursor @test-env/env "TVec" ["TVec.nil" "TVec.cons"] "TVec.rec")))))

(deftest test-vec-backward-compat
  (testing "Non-indexed types still work"
    (reset! state/lean-env (ind/define-inductive (s/env) "TColor2" '[] [['red []] ['green []] ['blue []]]))
    (is (some? (lookup "TColor2")))
    (is (some? (lookup "TColor2.red")))
    (is (some? (lookup "TColor2.rec")))
    (is (= 0 (:num-indices (lookup "TColor2.rec"))) "non-indexed type has 0 indices")))

;; --- Fin: bounded natural ---------------------------------------------------------------

(deftest test-fin-definition
  (testing "Define Fin : Nat -> Type (bounded naturals)"
    (ind/define-inductive (s/env) "TFin"
      '[]
      [['zero ['n 'Nat] ['(+ n 1)]]
       ['succ ['n 'Nat 'i '(TFin n)] ['(+ n 1)]]]
      :indices '[n Nat])
    (is (some? (lookup "TFin")))
    (is (some? (lookup "TFin.zero")))
    (is (some? (lookup "TFin.succ")))
    (is (some? (lookup "TFin.rec")))
    (let [rec-ci (lookup "TFin.rec")]
      (is (= 0 (:num-params rec-ci)) "0 params")
      (is (= 1 (:num-indices rec-ci)) "1 index (n)"))
    (is (map? (check-generated-recursor @test-env/env "TFin" ["TFin.zero" "TFin.succ"] "TFin.rec")))))
