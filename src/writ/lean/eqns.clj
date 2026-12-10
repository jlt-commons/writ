(ns writ.lean.eqns
  "The equation inventory, following Lean/Meta/Eqns.lean (registerEqnThms,
  getEqnsFor?) and Lean/Elab/PreDefinition/Eqns.lean, v4.33.1.  The
  elaborator records the admitted equations of a definition here; an
  auxiliary matcher's equations are kept apart from its owner's.

  Ported from Ansatz's src/ansatz/eqns.clj (Apache 2.0).  See NOTICE."
  (:require [writ.lean.env :as env]
            [writ.lean.name :as name]))

(defn- decl-name [n]
  (if (instance? writ.kernel.name.Name n) n (name/from-string (str n))))

(defn eqns-for
  "The ordered admitted equations owned by this declaration (not its
  auxiliary matchers).  nil means no inventory; [] is a recorded empty
  inventory.  Inspect errors-for too."
  [env n]
  (get (env/get-extension env :eqns {}) (decl-name n)))

(defn errors-for [env n]
  (get (env/get-extension env :eqns-errors {}) (decl-name n) []))

(defn register-eqn-thms
  "Record installed theorems only.  Errors are kept as data.  Like Lean's
  registerEqnThms, this records provenance; it admits nothing."
  [env n equations errors]
  (let [n (decl-name n) equations (vec (distinct (map decl-name equations)))
        errors (mapv #(assoc (ex-data %) :message (ex-message %)) errors)]
    (doseq [eqn equations]
      (let [ci (env/lookup env eqn)]
        (when-not (and ci (env/thm? ci))
          (throw (ex-info "Equation inventory refers to an uninstalled theorem"
                          {:kind :eqns-metadata-error :definition n :equation eqn})))))
    (-> env
        (env/update-extension :eqns {} assoc n equations)
        (env/update-extension :eqns-errors {} assoc n errors))))

(defn get-unfold-eqn-for?
  "Lean Meta/Eqns.lean getUnfoldEqnFor?: the existing unfold theorem
  `f.eq_def` (realized by writ.lean.elab.eqns/realize-unfold-eqn*), or a
  well-founded definition's `f._fuel_unfold`."
  [environment n]
  (some (fn [suffix]
          (let [eqn (name/mk-str (decl-name n) suffix)]
            (when (env/lookup environment eqn) eqn)))
        ["eq_def" "_fuel_unfold"]))

(defn already-generated?
  "Lean Meta/Eqns.lean alreadyGenerated?: imported sequential eq_1, eq_2, ...
  Never includes auxiliary matcher equations or guesses conditional variants."
  [environment n]
  (let [n (decl-name n)]
    (loop [i 1 equations []]
      (let [equation (name/mk-str n (str "eq_" i))
            ci (env/lookup environment equation)]
        (if (and ci (env/thm? ci))
          (recur (inc i) (conj equations equation))
          (when (seq equations) equations))))))

(defn get-eqns-for?
  "Lean getEqnsFor?Core: the local inventory first, else imported equations."
  [environment n]
  (when-let [errors (seq (errors-for environment n))]
    (throw (ex-info "Tactic error: definition has equation generation errors"
                    {:kind :tactic-error :definition (decl-name n) :errors (vec errors)})))
  (let [equations (eqns-for environment n)]
    (if (some? equations) equations (already-generated? environment n))))
