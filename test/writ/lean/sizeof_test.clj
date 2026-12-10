(ns writ.lean.sizeof-test
  "Lean's SizeOf construction (Meta/SizeOf.lean) over Lean's Init.  Lean
  parity: Ansatz's test/lean-parity/dsl/size_of.lean (observed with Lean
  v4.36.0).  The inductives Ansatz declares through its elaborator are
  declared here as kernel terms, then derived as its frontend does
  (writ.lean.sizeof-support).

  Ported from Ansatz's test/ansatz/sizeof_test.clj (Apache 2.0).  See
  NOTICE."
  (:require [clojure.test :refer [deftest testing is]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap l1 type0 nat pi fun]]
            [writ.lean.level :as lvl]
            [writ.lean.sizeof-support :as sz :refer [size-of summands]]
            [writ.lean.tc :as tc]
            [writ.lean.test-env :as test-env]
            [writ.lean.tactic.instance :as instance]
            [writ.lean.meta.constructions.size-of :as size-of]))

(def ^:private bool (c "Bool"))
(def ^:private unit (c "Unit"))
(defn- lt [a b] (ap (c "LT.lt" lvl/zero) nat (c "instLTNat") a b))

(def ^:private base (delay (sz/ensure-sizeof-instances @test-env/env)))

(def ^:private env*
  (delay
    (let [szopt #(e/app (c "SzOpt") %)
          szl #(e/app (c "SzL") %)
          d (fn [env t ctors] (sz/define env [] 0 [[t type0 ctors]]))]
      (-> @base
          (sz/define [] 1 [["SzOpt" (pi [α type0] type0)
                            [["SzOpt.none" (pi [^:implicit α type0] (szopt α))]
                             ["SzOpt.some" (pi [^:implicit α type0 a α] (szopt α))]]]])
          (d "SzWrap" [["SzWrap.w" (pi [v (szopt nat)] (c "SzWrap"))]])
          (d "SzTree" [["SzTree.leaf" (c "SzTree")]
                       ["SzTree.node" (pi [l (c "SzTree") r (c "SzTree") k nat] (c "SzTree"))]])
          (d "SzFlag" [["SzFlag.mk" (pi [b bool f (s/arrow nat nat) g (s/arrow unit nat)] (c "SzFlag"))]])
          (d "SzOptWrap" [["SzOptWrap.w" (pi [v (e/app (c "Option" lvl/zero) nat)] (c "SzOptWrap"))]])
          (d "SzLazy" [["SzLazy.nil" (c "SzLazy")] ["SzLazy.cons" (pi [t (s/arrow unit (c "SzLazy"))] (c "SzLazy"))]])
          (d "SzEsc" [["SzEsc.mk" (pi [f (s/arrow (e/app (c "SizeOf" l1) nat) nat) k nat] (c "SzEsc"))]])
          (sz/define [] 1 [["SzL" (pi [α type0] type0)
                            [["SzL.nil" (pi [^:implicit α type0] (szl α))]
                             ["SzL.cons" (pi [^:implicit α type0 h α t (szl α)] (szl α))]]]])
          (d "SzPos" [["SzPos.mk" (pi [k nat h (lt (e/lit-nat 0) k)] (c "SzPos"))]])))))

(defn- ci [s] (s/lookup @env* s))

(deftest applied-field-type-uses-synthesized-instance
  (testing "a parameter gets a local [SizeOf α] dictionary (Lean mkLocalInstances)"
    (is (= [:implicit :inst-implicit :default] (s/binder-infos (:type (ci "SzOpt._sizeOf_1")))))
    (is (= [:default :inst-implicit] (s/binder-infos (:type (ci "SzOpt._sizeOf_inst")))) "instance takes the parameter explicitly")
    (is (= [:implicit :inst-implicit :default] (s/binder-infos (:type (ci "SzOpt.some.sizeOf_spec"))))))
  (testing "SzWrap.w (v : SzOpt Nat): the spec is 1 + sizeOf v at SzOpt._sizeOf_inst Nat instSizeOfNat"
    (let [rhs (nth (e/get-app-args (s/conclusion (:type (ci "SzWrap.w.sizeOf_spec")))) 2)
          [one sv] (summands rhs)
          [_ inst _] (e/get-app-args sv)]
      (is (= (e/lit-nat 1) one))
      (is (= (ap (c "SzOpt._sizeOf_inst") nat (c "instSizeOfNat")) inst))))
  (testing "sizeOf (SzWrap.w (SzOpt.some 3)) = 5 in the kernel, as in Lean"
    (let [t (e/app (c "SzWrap.w") (ap (c "SzOpt.some") nat (e/lit-nat 3)))]
      (is (tc/is-def-eq (tc/mk-tc-state @env*) (size-of (c "SzWrap") (c "SzWrap._sizeOf_inst") t) (e/lit-nat 5)))))
  (testing "the instances are registered and the specs are kernel-checked theorems"
    (let [registered (set (map (comp str :name) (get (env/get-extension @env* :instances {}) (n "SizeOf"))))]
      (doseq [t ["SzOpt" "SzWrap" "SzTree" "SzFlag" "SzPos"]]
        (is (contains? registered (str t "._sizeOf_inst")) t)))
    (doseq [s ["SzOpt.some.sizeOf_spec" "SzWrap.w.sizeOf_spec" "SzTree.node.sizeOf_spec" "SzPos.mk.sizeOf_spec"]]
      (is (env/thm? (ci s)) s)
      (is (env/verifies? @env* (:type (ci s)) (:value (ci s))) s))))

(deftest recursive-fields-and-ignored-fields
  (testing "_sizeOf_1 adds the induction hypotheses (typed Nat) and sizeOf k for the Nat field"
    (let [v (:value (ci "SzTree._sizeOf_1"))
          [_ args] (e/get-app-fn-args (e/lam-body v))
          node-minor (nth args 2)
          binders (loop [x node-minor acc []] (if (e/lam? x) (recur (e/lam-body x) (conj acc (e/lam-type x))) acc))]
      (is (= [nat nat] (subvec binders 3)) "l_ih r_ih : Nat")
      (is (= 4 (count (summands (s/strip-lams node-minor)))))))
  (testing "the spec spells recursive fields as sizeOf l through the type's own instance"
    (let [rhs (nth (e/get-app-args (s/conclusion (:type (ci "SzTree.node.sizeOf_spec")))) 2)
          insts (mapv #(second (e/get-app-args %)) (rest (summands rhs)))]
      (is (= [(c "SzTree._sizeOf_inst") (c "SzTree._sizeOf_inst") (c "instSizeOfNat")] insts))))
  (testing "a higher-order field is ignored, a Unit → _ field is not (Lean ignoreField)"
    (let [rhs (nth (e/get-app-args (s/conclusion (:type (ci "SzFlag.mk.sizeOf_spec")))) 2)]
      (is (= [bool (e/arrow unit nat)] (mapv #(first (e/get-app-args %)) (rest (summands rhs)))))))
  (testing "a structure with a proof field gets the same declarations"
    (is (= 3 (count (summands (nth (e/get-app-args (s/conclusion (:type (ci "SzPos.mk.sizeOf_spec")))) 2))))
        "1 + sizeOf n + sizeOf h")))

(deftest indexed-family
  (let [szvec (fn [a k] (ap (c "SzVec") a k))
        out (sz/define @env* [] 1
              [["SzVec" (pi [a type0 k nat] type0)
                [["SzVec.nil" (pi [^:implicit a type0] (szvec a (e/lit-nat 0)))]
                 ["SzVec.cons" (pi [^:implicit a type0 k nat x a xs (szvec a k)] (szvec a (e/app (c "Nat.succ") k)))]]]])]
    (testing "indices are implicit arguments of _sizeOf_1 and arguments of the instance"
      (is (= [:implicit :inst-implicit :implicit :default] (s/binder-infos (:type (s/lookup out "SzVec._sizeOf_1")))))
      (is (= 3 (count (s/binder-infos (:type (s/lookup out "SzVec._sizeOf_inst")))))))
    (testing "the cons spec counts every field: 1 + sizeOf n + sizeOf x + sizeOf xs"
      (let [spec (s/lookup out "SzVec.cons.sizeOf_spec")]
        (is (= 4 (count (summands (nth (e/get-app-args (s/conclusion (:type spec))) 2)))))
        (is (env/verifies? out (:type spec) (:value spec)))))))

(deftest installation-is-atomic
  (let [out (s/define-inductive @env* [] 0 [["SzAtomic" type0 [["SzAtomic.mk" (pi [k nat] (c "SzAtomic"))]]]])]
    (with-redefs [size-of/mk-size-of-spec (fn [& _] (throw (ex-info "spec failure" {})))]
      (is (thrown-with-msg? Exception #"spec failure" (sz/derive-sizeof out "SzAtomic"))
          "a failed spec is an exception, never a partial environment"))
    (is (nil? (s/lookup out "SzAtomic._sizeOf_1")))
    (is (nil? (s/lookup out "SzAtomic._sizeOf_inst")))))

(deftest lean-values-on-bundled-init
  (let [st (tc/mk-tc-state @env*)]
    (testing "Wrap.w (some 3) has size 5: Option's instance is generated where the env omits it"
      (is (some? (ci "Option._sizeOf_inst")))
      (is (tc/is-def-eq st (size-of (c "SzOptWrap") (c "SzOptWrap._sizeOf_inst")
                                    (e/app (c "SzOptWrap.w") (ap (c "Option.some" lvl/zero) nat (e/lit-nat 3))))
                        (e/lit-nat 5))))
    (testing "Flag.mk true id (fun _ => 4) has size 6: Bool's instance and the thunk instance"
      (is (tc/is-def-eq st (size-of (c "SzFlag") (c "SzFlag._sizeOf_inst")
                                    (ap (c "SzFlag.mk") (c "Bool.true") (fun [x nat] x) (fun [u unit] (e/lit-nat 4))))
                        (e/lit-nat 6))))
    (testing "a recursive Unit → T field: the spec's sizeOf t agrees with the IH at ()"
      (let [spec (ci "SzLazy.cons.sizeOf_spec")]
        (is (some? spec))
        (is (env/verifies? @env* (:type spec) (:value spec)))))
    (testing "a field's own telescope binder never serves as a local instance"
      (let [rhs (nth (e/get-app-args (s/conclusion (:type (ci "SzEsc.mk.sizeOf_spec")))) 2)]
        (is (= [(c "instSizeOfNat")] (mapv #(second (e/get-app-args %)) (rest (summands rhs)))))))))

(deftest default-instance-has-lean-low-priority
  (let [out (s/define-inductive @env* [] 0 [["SzBare" type0 [["SzBare.mk" (c "SzBare")]]]])
        seven (env/mk-def (n "szSeven") [] (e/app (c "SizeOf" l1) (c "SzBare"))
                          (ap (c "SizeOf.mk" l1) (c "SzBare") (fun [x (c "SzBare")] (e/lit-nat 7))))
        env (instance/add-instance (env/check-constant out seven) (n "szSeven") :priority 50)
        r (instance/synthesize env (instance/index-for env) (e/app (c "SizeOf" l1) (c "SzBare")))]
    (is (= "instSizeOfDefault" (str (e/const-name (e/get-app-fn r)))) "low = 100 beats priority 50")))

(deftest verification-regressions
  (testing "Option's instance does not depend on declaration order"
    (let [szbox #(e/app (c "SzBox") %)
          out (sz/define @base [] 1 [["SzBox" (pi [α type0] type0)
                                      [["SzBox.mk" (pi [^:implicit α type0 a α] (szbox α))]]]])
          opt-nat (e/app (c "Option" lvl/zero) nat)
          t (ap (c "SzBox.mk") opt-nat (ap (c "Option.some" lvl/zero) nat (e/lit-nat 3)))
          inst (instance/synthesize out (instance/index-for out) (e/app (c "SizeOf" l1) (szbox opt-nat)))]
      (is (some? (s/lookup out "Option._sizeOf_inst")) "prepared with the prelude, before any Option field")
      (is (tc/is-def-eq (tc/mk-tc-state out) (size-of (szbox opt-nat) inst t) (e/lit-nat 5)))))
  (testing "a dictionary field of one constructor is not a local instance for the next"
    (let [out (sz/define @env* [] 0 [["SzDict" type0 [["SzDict.dict" (pi [d (e/app (c "SizeOf" l1) nat)] (c "SzDict"))]
                                                     ["SzDict.num" (pi [k nat] (c "SzDict"))]]]])
          rhs (nth (e/get-app-args (s/conclusion (:type (s/lookup out "SzDict.num.sizeOf_spec")))) 2)]
      (is (= [(c "instSizeOfNat")] (mapv #(second (e/get-app-args %)) (rest (summands rhs))))))))
