(ns writ.lean.meta.constructions.rec-on
  "The recOn construction: Lean/Meta/Constructions/RecOn.lean, mkRecOn (55f80e10).

   Ported from Ansatz's src/ansatz/meta/constructions/rec_on.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.meta.constructions.util :as u]
            [writ.lean.meta.constructions.cases-on :as cases-on]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.level :as lvl]))

(declare mk-rec-on-from-rec)

(defn- mk-rec-on-via-cases-on
  "Lean 4.36 mkRecOnViaCasesOn?: `recOn := casesOn` when `casesOn` exists and is built from
   projections (a nonrecursive, index-free type: both have the same type)."
  [env n target]
  (let [cases (env/lookup env (name/from-string (str n ".casesOn")))]
    (when (and cases (cases-on/cases-on-via-projs? env n))
      (-> (env/check-constant
           env (u/mk-definition-val-inferring-unsafe env target (vec (:level-params cases)) (:type cases)
                                                     (u/const' (str n ".casesOn") (mapv lvl/param (:level-params cases)))
                                                     :abbrev))
          (u/set-reducible target)))))

(defn mk-rec-on
  ([env n] (mk-rec-on env n (str n ".recOn")))
  ([env n target]
   (or (mk-rec-on-via-cases-on env n target)
       (mk-rec-on-from-rec env n target))))

(defn- mk-rec-on-from-rec
  ([env n target]
   (let [rec (env/lookup! env (name/from-string (str n ".rec")))
         ctx (u/context env)
         [xs t] (u/forall-telescope ctx (:type rec))
         ac (- (count xs) (:num-minors rec) (:num-indices rec) 1)
         vs (vec (concat (subvec xs 0 ac) (subvec xs (+ ac (:num-minors rec)))
                         (subvec xs ac (+ ac (:num-minors rec)))))
         val (u/app (u/const' (:name rec) (mapv lvl/param (:level-params rec))) xs)]
     (u/add-reducible-definition env ctx target (vec (:level-params rec)) vs t val))))
