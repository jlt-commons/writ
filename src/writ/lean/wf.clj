(ns writ.lean.wf
  "The parts of Ansatz's well-founded-recursion namespace the definition
  front end uses: elab-signature (a signature elaborated fvar-first into its
  ∀-telescope) and the SizeOf derivation an a/inductive or a/structure runs
  (Lean's mkSizeOfInstances, with the SizeOf prelude it needs).

  Well-founded recursion itself (WellFounded.fix encoding, GuessLex measure
  inference, decreasing proofs) is not ported: the Clojure model recurses
  structurally or through fuel.  wf-guess-measure therefore finds no measure,
  so a recursion that is not structural is refused with
  :non-structural-recursion, and define-verified-wf refuses outright.

  Ported from Ansatz's src/ansatz/wf.clj (Apache 2.0).  See NOTICE."
  (:require [writ.lean.attrs :as attrs]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.elaborate :as elab]
            [writ.lean.meta.constructions.size-of :as size-of]
            [writ.lean.tactic.instance :as instance]))

(def ^:dynamic *verbose*
  "Report skipped SizeOf derivations."
  false)

(def ^:private wf-fix-counter (atom 9100000))
(defn- wf-fix-fresh [] (swap! wf-fix-counter inc))

(defn elab-signature
  "fvar-first elaboration of an a/defn signature: each parameter type
  elaborates with the earlier parameters in scope as fvars (a dependent
  telescope), the return type with all of them; the ∀-telescope is rebuilt
  by abstraction (mkForallFVars).  {:param-types :ret-ansatz :type-ansatz}."
  [env pairs ret-type-form]
  (let [n (count pairs)
        ids (vec (repeatedly n wf-fix-fresh))
        [lctx ptys]
        (loop [i 0 lctx {} acc []]
          (if (= i n) [lctx acc]
              (let [[pn pt _] (nth pairs i)
                    ty (elab/elaborate-in-context env lctx pt nil {:type-position true})
                    lctx' (assoc lctx (nth ids i) {:name (name/binder pn) :type ty :tag :local})]
                (recur (inc i) lctx' (conj acc ty)))))
        ;; binder types and the return type / theorem statement are types: a
        ;; comparison there is a proposition, as in Lean
        ret (elab/elaborate-in-context env lctx ret-type-form nil {:type-position true})
        type-ansatz (loop [i (dec n) body (e/abstract-many ret ids)]
                      (if (< i 0) body
                          (let [[pn _ binfo] (nth pairs i)]
                            (recur (dec i)
                                   (e/forall' (str pn)
                                              (e/abstract-many (nth ptys i) (subvec ids 0 i))
                                              body (or binfo :default))))))]
    {:param-types ptys :ret-ansatz ret :type-ansatz type-ansatz}))

(defn wf-guess-measure
  "Lean's GuessLex.  Not ported (see the namespace doc): no measure."
  [_pairs _body-form _fn-name _n]
  nil)

(defn define-verified-wf
  "Well-founded recursion is not ported (see the namespace doc)."
  [fn-name _params _ret-type-form _body-form _measure-form]
  (throw (ex-info (str "Cannot verify `" fn-name "`: well-founded recursion (:termination-by) is not "
                       "supported; write the recursion structurally or through a fuel argument")
                  {:kind :non-structural-recursion :fn fn-name})))

;; --- SizeOf ---------------------------------------------------------------------------

(defn- register-size-of-specs
  "Lean registers every `C.sizeOf_spec` as a simp lemma (simpAttr.add thmName default .global)."
  [[env types]]
  (let [ctors (mapcat #(:ctors (env/lookup env (name/from-string %))) types)]
    (first (attrs/import-attr-tuples
            env (mapv (fn [c] ["simp" (str c ".sizeOf_spec") nil 1000]) ctors) {}))))

(defn wf-ensure-sizeof-instances
  "Lean registers `instSizeOfNat`, `Prod._sizeOf_inst` and `List._sizeOf_inst` at the default
  priority and `instSizeOfDefault` (Init/SizeOf.lean) at `low`, so synthesis of a field's
  `SizeOf` instance always succeeds.  Register what is present, and add Lean's own
  `default.sizeOf` / `instSizeOfDefault` / `instSizeOfForallUnit` when absent."
  [env]
  (let [has? #(env/lookup env (name/from-string %))
        registered? (fn [env n] (some #(= (name/from-string n) (:name %))
                                      (get (env/get-extension env :instances {}) (name/from-string "SizeOf"))))
        env (reduce (fn [env n] (if (and (has? n) (not (registered? env n)))
                                  (instance/register-instance env (name/from-string n)) env))
                    env ["instSizeOfNat" "Prod._sizeOf_inst" "List._sizeOf_inst"])
        un (name/from-string "u") U (lvl/param un)
        nat (e/const' (name/from-string "Nat") [])
        a (e/sort' U)
        env (if (has? "default.sizeOf") env
                ;; protected def default.sizeOf (α : Sort u) : α → Nat | _ => 0
                (env/check-constant
                 env (env/mk-def (name/from-string "default.sizeOf") [un]
                                 (e/forall' "α" a (e/arrow (e/bvar 0) nat) :default)
                                 (e/lam "α" a (e/lam "x" (e/bvar 0)
                                                     (e/app* (e/const' (name/from-string "OfNat.ofNat") [lvl/zero]) nat
                                                             (e/lit-nat 0)
                                                             (e/app (e/const' (name/from-string "instOfNatNat") []) (e/lit-nat 0)))
                                                     :default) :default))))
        env (if (has? "instSizeOfDefault") env
                ;; instance (priority := low) instSizeOfDefault (α : Sort u) : SizeOf α
                (env/check-constant
                 env (env/mk-def (name/from-string "instSizeOfDefault") [un]
                                 (e/forall' "α" a (e/app (e/const' (name/from-string "SizeOf") [U]) (e/bvar 0)) :default)
                                 (e/lam "α" a (e/app* (e/const' (name/from-string "SizeOf.mk") [U]) (e/bvar 0)
                                                      (e/app (e/const' (name/from-string "default.sizeOf") [U]) (e/bvar 0)))
                                        :default))))
        env (if (registered? env "instSizeOfDefault") env
                ;; Init/Notation.lean: `low` = 100
                (instance/register-instance env (name/from-string "instSizeOfDefault") :priority 100))
        u1 (name/from-string "u_1") U1 (lvl/param u1)
        unit (e/const' (name/from-string "Unit") [])
        ;; instance [SizeOf α] : SizeOf (Unit → α) where sizeOf f := sizeOf (f ())
        thunk-level (lvl/imax (lvl/succ lvl/zero) U1)
        env (if (has? "instSizeOfForallUnit") env
                (env/check-constant
                 env (env/mk-def (name/from-string "instSizeOfForallUnit") [u1]
                                 (e/forall' "α" (e/sort' U1)
                                            (e/forall' "inst" (e/app (e/const' (name/from-string "SizeOf") [U1]) (e/bvar 0))
                                                       (e/app (e/const' (name/from-string "SizeOf") [thunk-level])
                                                              (e/arrow unit (e/bvar 2)))
                                                       :inst-implicit)
                                            :implicit)
                                 (e/lam "α" (e/sort' U1)
                                        (e/lam "inst" (e/app (e/const' (name/from-string "SizeOf") [U1]) (e/bvar 0))
                                               (e/app* (e/const' (name/from-string "SizeOf.mk") [thunk-level])
                                                       (e/arrow unit (e/bvar 2))
                                                       (e/lam "f" (e/arrow unit (e/bvar 2))
                                                              (e/app* (e/const' (name/from-string "SizeOf.sizeOf") [U1])
                                                                      (e/bvar 2) (e/bvar 1)
                                                                      (e/app (e/bvar 0) (e/const' (name/from-string "Unit.unit") [])))
                                                              :default))
                                               :inst-implicit)
                                        :implicit))))
        env (if (registered? env "instSizeOfForallUnit") env
                (instance/register-instance env (name/from-string "instSizeOfForallUnit")))]
    ;; Lean's Init generates these types' instances (Init/SizeOf.lean and the inductive
    ;; compiler); a smaller tier may omit them, and synthesis would then pick the zero default
    (reduce (fn [env t]
              (if (and (size-of/shape-eligible? env t) (size-of/defaulted? env t))
                (register-size-of-specs (size-of/mk-size-of-instances env t))
                env))
            env ["PUnit" "Bool" "Option" "Sum" "PSum" "Except" "Prod" "PProd" "Subtype" "Sigma" "PSigma"
                 "Fin" "Ordering" "PLift" "ULift" "Int"])))

(defn wf-derive-sizeof!
  "Lean's mkSizeOfInstances for a DSL inductive or structure: `<T>._sizeOf_1`, the instance
  `<T>._sizeOf_inst` and the `@[simp]` equations `<ctor>.sizeOf_spec`.  Installed in one env
  update, or not at all: an unsupported shape is a no-op, and a failure is reported in verbose
  mode and leaves the env unchanged.  Ansatz loads Lean's SizeOf prelude from an export when the
  env lacks it; writ's Init carries the SizeOf class, so a missing class is an unsupported env."
  [ind-name-str]
  (try
    (when (and (env/lookup @state/lean-env (name/from-string "SizeOf"))
               (size-of/shape-eligible? @state/lean-env ind-name-str)
               (size-of/block-supported? @state/lean-env ind-name-str))
      (swap! state/lean-env
             (fn [env]
               (register-size-of-specs
                (size-of/mk-size-of-instances (wf-ensure-sizeof-instances env) ind-name-str))))
      (when *verbose*
        (println (str "  ✓ " ind-name-str " SizeOf derived"))))
    (catch Exception t
      (when *verbose*
        (println (str "  sizeOf derivation skipped for " ind-name-str ": " (ex-message t)))))))
