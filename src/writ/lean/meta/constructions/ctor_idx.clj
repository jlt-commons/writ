(ns writ.lean.meta.constructions.ctor-idx
  "The ctorIdx construction: Lean/Meta/Constructions/CtorIdx.lean, mkCtorIdx (55f80e10).

   Ported from Ansatz's src/ansatz/meta/constructions/ctor_idx.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.meta.constructions.util :as u]
            [writ.lean.expr :as e]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.level :as lvl]))

(defn mk-ctor-idx [env n]
  (let [info (env/lookup! env (name/from-string (str n))) ctx (u/context env)
        cases (env/lookup! env (name/from-string (str n ".casesOn")))]
    (if (or (env/unsafe-ci? info) (u/prop-former? ctx (:type info))
            (<= (count (:level-params cases)) (count (:level-params info)))
            (env/lookup env (name/from-string (str n ".ctorIdx")))) env
        (let [us (mapv lvl/param (:level-params info))
              [xs _] (u/forall-telescope ctx (:type info) (+ (:num-params info) (:num-indices info)))
              _ (u/implicit! ctx xs)
              params (subvec xs 0 (:num-params info)) indices (subvec xs (:num-params info))
              x (u/local-decl ctx "x" (u/app (u/const' n us) xs))
              nat (u/const' "Nat" [])
              val (if (= 1 (count (:ctors info))) (e/lit-nat 0)
                      (u/app (u/const' (str n ".casesOn") (into [(lvl/succ lvl/zero)] us))
                             (concat params [(u/mk-lambda-fvars ctx (conj indices x) nat)] indices [x]
                                     (map (fn [c]
                                            (let [ci (env/lookup! env c)
                                                  [ys _] (u/forall-telescope ctx
                                                                             (u/instantiate-forall ctx (:type ci) params) (:num-fields ci))]
                                              (u/mk-lambda-fvars ctx ys (e/lit-nat (:cidx ci))))) (:ctors info)))))
              decl (u/mk-definition ctx (str n ".ctorIdx") (vec (:level-params info)) (conj xs x) nat val)
              decl (u/mk-definition-val-inferring-unsafe env (:name decl) (vec (:level-params info))
                                                         (:type decl) (:value decl) {:regular (inc (u/get-max-height env (:value decl)))})
              env (env/check-constant env decl)]
        ;; Lean also emits this deprecated alias for enumeration types.
          (if (u/is-enum-type? env info)
            (u/add-definition env ctx (str n ".toCtorIdx") (vec (:level-params info)) []
                              (u/mk-forall-fvars ctx (conj xs x) nat) (u/const' (str n ".ctorIdx") us))
            env)))))
