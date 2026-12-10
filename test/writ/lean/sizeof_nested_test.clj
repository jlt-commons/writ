(ns writ.lean.sizeof-nested-test
  "SizeOf for mutual and nested inductives (Lean Meta/SizeOf.lean):
  _sizeOf_i per motive, an instance per type of the block, auxiliary
  lemmas for the nested containers, and every constructor's spec.  Lean
  parity: Ansatz's test/lean-parity/dsl/sizeof_nested.lean.

  Ported from Ansatz's test/ansatz/sizeof_nested_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap type0 nat pi]]
            [writ.lean.level :as lvl]
            [writ.lean.sizeof-support :as sz :refer [size-of]]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]))

(defn- list-of [t] (e/app (c "List" lvl/zero) t))

(def ^:private env*
  (delay
    (let [d (fn [env t ctors] (sz/define env [] 0 [[t type0 ctors]]))
          tree (c "SzTree") forest (c "SzForest")
          rose #(e/app (c "SzRose") %)
          box #(e/app (c "SzBox") %)
          un (n "u") u (lvl/param un)
          wrapu (fn [lv t] (e/app (c "SzWrapU" lv) t))]
      (-> (sz/ensure-sizeof-instances @test-env/env)
          ;; mutual inductive SzTree | leaf | node (t : SzTree) (f : SzForest)
          ;;           inductive SzForest | nil | cons (t : SzTree) (f : SzForest)
          (sz/define [] 0 [["SzTree" type0 [["SzTree.leaf" tree] ["SzTree.node" (pi [t tree f forest] tree)]]]
                           ["SzForest" type0 [["SzForest.nil" forest] ["SzForest.cons" (pi [t tree f forest] forest)]]]])
          (sz/define [] 1 [["SzRose" (pi [α type0] type0)
                            [["SzRose.node" (pi [^:implicit α type0 a α cs (list-of (rose α))] (rose α))]]]])
          (d "SzDeep" [["SzDeep.node" (pi [css (list-of (list-of (c "SzDeep")))] (c "SzDeep"))]])
          (d "SzThunk" [["SzThunk.leaf" (c "SzThunk")]
                        ["SzThunk.node" (pi [f (s/arrow (c "Unit") (list-of (c "SzThunk")))] (c "SzThunk"))]])
          (d "SzFn" [["SzFn.leaf" (c "SzFn")] ["SzFn.node" (pi [f (s/arrow nat (list-of (c "SzFn")))] (c "SzFn"))]])
          (d "SzVecUse" [["SzVecUse.node" (pi [v (e/app (c "Fin") (e/lit-nat 2)) xs (list-of (c "SzVecUse"))] (c "SzVecUse"))]])
          ;; a container whose own constructor has a function field and a field after it
          (sz/define [] 1 [["SzBox" (pi [α type0] type0)
                            [["SzBox.mk" (pi [^:implicit α type0 f (s/arrow nat nat) k nat v α] (box α))]]]])
          (d "SzUseBox" [["SzUseBox.leaf" (c "SzUseBox")] ["SzUseBox.node" (pi [b (box (c "SzUseBox"))] (c "SzUseBox"))]])
          ;; a universe-polymorphic container nesting a List at its own level
          (sz/define [un] 1 [["SzWrapU" (pi [α (e/sort' (lvl/succ u))] (e/sort' (lvl/succ u)))
                              [["SzWrapU.mk" (pi [^:implicit α (e/sort' (lvl/succ u)) xs (e/app (c "List" u) α)]
                                                 (wrapu u α))]]]])
          (d "SzUseWrap" [["SzUseWrap.leaf" (c "SzUseWrap")]
                          ["SzUseWrap.node" (pi [w (wrapu lvl/zero (c "SzUseWrap"))] (c "SzUseWrap"))]])))))

(defn- ci [s] (s/lookup @env* s))

(deftest a-mutual-block
  (doseq [s ["SzTree._sizeOf_1" "SzTree._sizeOf_2" "SzTree._sizeOf_inst" "SzForest._sizeOf_inst"
             "SzTree.node.sizeOf_spec" "SzForest.cons.sizeOf_spec" "SzForest.nil.sizeOf_spec"]]
    (is (some? (ci s)) s))
  (testing "Forest's instance is the block's second function"
    (is (re-find #"SzTree\._sizeOf_2" (e/->string (:value (ci "SzForest._sizeOf_inst")))))))

(deftest a-nested-type
  (doseq [s ["SzRose._sizeOf_1" "SzRose._sizeOf_2" "SzRose._sizeOf_inst" "SzRose._sizeOf_2_eq"
             "SzRose.node.sizeOf_spec"]]
    (is (some? (ci s)) s))
  (testing "no instance for the List auxiliary"
    (is (nil? (ci "SzRose._sizeOf_inst_1"))))
  (testing "the aux lemma: ∀ {α} [SizeOf α] (x : List (Rose α)), _sizeOf_2 x = sizeOf x"
    (is (= [:implicit :inst-implicit :default] (s/binder-infos (:type (ci "SzRose._sizeOf_2_eq"))))))
  (testing "the spec is stated with List's own sizeOf and is a checked theorem"
    (is (env/thm? (ci "SzRose.node.sizeOf_spec")))
    (is (env/verifies? @env* (:type (ci "SzRose.node.sizeOf_spec")) (:value (ci "SzRose.node.sizeOf_spec"))))
    (is (= [:implicit :inst-implicit :default :default] (s/binder-infos (:type (ci "SzRose.node.sizeOf_spec"))))))
  (testing "the kernel computes sizeOf (Rose.node 0 [Rose.node 0 []]) = 5"
    (let [rose (e/app (c "SzRose") nat)
          node (fn [a cs] (ap (c "SzRose.node") nat a cs))
          nil* (e/app (c "List.nil" lvl/zero) rose)
          cons* (fn [x xs] (ap (c "List.cons" lvl/zero) rose x xs))
          inst (ap (c "SzRose._sizeOf_inst") nat (c "instSizeOfNat"))]
      (is (tc/is-def-eq (tc/mk-tc-state @env*)
                        (size-of rose inst (node (e/lit-nat 0) (cons* (node (e/lit-nat 0) nil*) nil*)))
                        (e/lit-nat 5))))))

(deftest doubly-nested
  (testing "List (List Deep) and List Deep: the outer lemma uses the inner one"
    (doseq [s ["SzDeep._sizeOf_2_eq" "SzDeep._sizeOf_3_eq" "SzDeep.node.sizeOf_spec"]]
      (is (some? (ci s)) s))
    (let [dom (e/forall-type (:type (ci "SzDeep._sizeOf_2")))
          [h [arg]] (e/get-app-fn-args dom)]
      (is (= "List" (str (e/const-name h))))
      (is (= "List" (str (e/const-name (e/get-app-fn arg)))) "_sizeOf_2 : List (List Deep) → Nat (Lean's order)"))))

(deftest the-mutual-specs-compute
  (is (tc/is-def-eq (tc/mk-tc-state @env*)
                    (size-of (c "SzTree") (c "SzTree._sizeOf_inst") (ap (c "SzTree.node") (c "SzTree.leaf") (c "SzForest.nil")))
                    (e/lit-nat 3))))

(deftest review-cases
  (testing "a Unit thunk returning a nested container: its spec uses the lemma at f ()"
    (is (some? (ci "SzThunk.node.sizeOf_spec")))
    (is (some? (ci "SzThunk._sizeOf_2_eq"))))
  (testing "an ignored function field needs no auxiliary lemma (Lean: Eq.refl)"
    (is (some? (ci "SzFn.node.sizeOf_spec")))
    (is (nil? (ci "SzFn._sizeOf_2_eq"))))
  (testing "a non-recursive field of a container type is not an induction hypothesis"
    (is (some? (ci "SzVecUse.node.sizeOf_spec"))))
  (testing "the spec at symbolic fields states List's own sizeOf on the right"
    (let [rhs (last (e/get-app-args (s/conclusion (:type (ci "SzRose.node.sizeOf_spec")))))
          last-summand (last (e/get-app-args rhs))]
      (is (= "SizeOf.sizeOf" (str (e/const-name (e/get-app-fn last-summand)))))
      (is (re-find #"List\._sizeOf_inst" (e/->string last-summand))))))

(deftest verification-cases
  (testing "a container's own fields (a function field, then data): positional IHs"
    (is (some? (ci "SzUseBox._sizeOf_2_eq")))
    (is (some? (ci "SzUseBox.node.sizeOf_spec"))))
  (testing "a polymorphic container's List at the instantiated universe: both lemmas and the spec"
    (doseq [s ["SzUseWrap._sizeOf_2_eq" "SzUseWrap._sizeOf_3_eq" "SzUseWrap.node.sizeOf_spec"]]
      (is (some? (ci s)) s)))
  (testing "an unsupported (indexed) container leaves the environment unchanged"
    (let [vec* (fn [a k] (ap (c "SzVec") a k))
          out (sz/define @env* [] 1
                [["SzVec" (pi [α type0 k nat] type0)
                  [["SzVec.vnil" (pi [^:implicit α type0] (vec* α (e/lit-nat 0)))]
                   ["SzVec.vcons" (pi [^:implicit α type0 k nat a α tl (vec* α k)] (vec* α (e/app (c "Nat.succ") k)))]]]])
          out (sz/define out [] 0 [["SzUseVec" type0 [["SzUseVec.leaf" (c "SzUseVec")]
                                                       ["SzUseVec.node" (pi [v (vec* (c "SzUseVec") (e/lit-nat 2))] (c "SzUseVec"))]]]])]
      (is (nil? (s/lookup out "SzUseVec._sizeOf_inst")))
      (is (some? (s/lookup out "SzUseVec.rec"))))))
