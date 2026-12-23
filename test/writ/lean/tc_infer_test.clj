(ns writ.lean.tc-infer-test
  "writ.lean.tc's two inferences: `infer-type` checks each application's argument against its
  domain, `infer-type-only` (Lean's Meta inferType) does not. simp and the discrimination tree
  use the second on the terms they build, which the kernel checks once at the end; checking each
  of them again made simp's work quadratic in the size of a goal under binders (writ-c7d.90)."
  (:require [clojure.test :refer [deftest is]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.reduce :as red]
            [writ.lean.tc :as tc]))

(def ^:private prop (e/sort' lvl/zero))
(def ^:private type0 (e/sort' (lvl/succ lvl/zero)))

(defn- state
  "f : Prop → Prop and a : Type, so `f a` is ill-typed."
  []
  (let [st (tc/mk-tc-state (env/empty-env))
        lctx (-> (:lctx st)
                 (red/lctx-add-local 1 "f" (e/forall' "p" prop prop :default))
                 (red/lctx-add-local 2 "a" type0))]
    (tc/attach-lctx st lctx)))

(deftest inference-without-checks-reads-the-type-off-the-function
  (let [st (state)
        fa (e/app (e/fvar 1) (e/fvar 2))]
    (is (= prop (tc/infer-type-only st fa)))
    (is (thrown? Exception (tc/infer-type st fa)) "checking inference refuses the argument")))

(deftest a-closed-type-inferred-without-checks-is-not-cached-for-checking
  (let [st (tc/mk-tc-state (env/empty-env))
        ;; (fun (p : Prop) => p) Type: ill-typed, and closed
        bad (e/app (e/lam "p" prop (e/bvar 0) :default) type0)]
    (is (some? (tc/infer-type-only st bad)))
    (is (thrown? Exception (tc/infer-type st bad)))))
