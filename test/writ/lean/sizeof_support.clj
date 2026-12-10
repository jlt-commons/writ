(ns writ.lean.sizeof-support
  "The SizeOf prelude the size-of tests need, and the derivation Ansatz's
  frontend runs after declaring an inductive (wf-derive-sizeof!): Lean
  registers instSizeOfNat, Prod._sizeOf_inst and List._sizeOf_inst at the
  default priority and instSizeOfDefault at low, so synthesis of a field's
  SizeOf instance always succeeds.  The Init subset omits the default
  instance and several types' generated instances; they are added here.

  Ported from Ansatz's src/ansatz/wf.clj, wf-ensure-sizeof-instances and
  wf-derive-sizeof! (Apache 2.0).  See NOTICE."
  (:require [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.inductive-support :as s :refer [n c ap nat l1]]
            [writ.lean.level :as lvl]
            [writ.lean.tactic.instance :as instance]
            [writ.lean.meta.constructions.size-of :as size-of]))

(defn- registered? [env s]
  (some #(= (n s) (:name %)) (get (env/get-extension env :instances {}) (n "SizeOf"))))

(defn ensure-sizeof-instances
  "env with Lean's SizeOf prelude registered and the generated instances of
  Init's types that it lacks."
  [env]
  (let [has? #(env/lookup env (n %))
        env (reduce (fn [env s] (if (and (has? s) (not (registered? env s))) (instance/register-instance env (n s)) env))
                    env ["instSizeOfNat" "Prod._sizeOf_inst" "List._sizeOf_inst"])
        un (n "u") U (lvl/param un) a (e/sort' U)
        sizeof (fn [u t] (e/app (e/const' (n "SizeOf") [u]) t))
        ;; protected def default.sizeOf (α : Sort u) : α → Nat | _ => 0
        env (if (has? "default.sizeOf") env
                (env/check-constant
                 env (env/mk-def (n "default.sizeOf") [un]
                                 (e/forall' (n "α") a (e/arrow (e/bvar 0) nat) :default)
                                 (e/lam (n "α") a (e/lam (n "x") (e/bvar 0)
                                                         (ap (c "OfNat.ofNat" lvl/zero) nat (e/lit-nat 0)
                                                             (e/app (c "instOfNatNat") (e/lit-nat 0)))
                                                         :default) :default))))
        ;; instance (priority := low) instSizeOfDefault (α : Sort u) : SizeOf α
        env (if (has? "instSizeOfDefault") env
                (env/check-constant
                 env (env/mk-def (n "instSizeOfDefault") [un]
                                 (e/forall' (n "α") a (sizeof U (e/bvar 0)) :default)
                                 (e/lam (n "α") a (ap (e/const' (n "SizeOf.mk") [U]) (e/bvar 0)
                                                      (e/app (e/const' (n "default.sizeOf") [U]) (e/bvar 0)))
                                        :default))))
        ;; Init/Notation.lean: low = 100
        env (if (registered? env "instSizeOfDefault") env
                (instance/register-instance env (n "instSizeOfDefault") :priority 100))
        ;; instance [SizeOf α] : SizeOf (Unit → α) where sizeOf f := sizeOf (f ())
        u1 (n "u_1") U1 (lvl/param u1)
        unit (c "Unit")
        thunk (lvl/imax l1 U1)
        env (if (has? "instSizeOfForallUnit") env
                (env/check-constant
                 env (env/mk-def (n "instSizeOfForallUnit") [u1]
                                 (e/forall' (n "α") (e/sort' U1)
                                            (e/forall' (n "inst") (sizeof U1 (e/bvar 0))
                                                       (sizeof thunk (e/arrow unit (e/bvar 2)))
                                                       :inst-implicit)
                                            :implicit)
                                 (e/lam (n "α") (e/sort' U1)
                                        (e/lam (n "inst") (sizeof U1 (e/bvar 0))
                                               (ap (e/const' (n "SizeOf.mk") [thunk])
                                                   (e/arrow unit (e/bvar 2))
                                                   (e/lam (n "f") (e/arrow unit (e/bvar 2))
                                                          (ap (e/const' (n "SizeOf.sizeOf") [U1])
                                                              (e/bvar 2) (e/bvar 1) (e/app (e/bvar 0) (c "Unit.unit")))
                                                          :default))
                                               :inst-implicit)
                                        :implicit))))
        env (if (registered? env "instSizeOfForallUnit") env
                (instance/register-instance env (n "instSizeOfForallUnit")))]
    ;; Lean's Init generates these types' instances; without them synthesis would pick the
    ;; zero default however a later declaration happened to be ordered
    (reduce (fn [env t]
              (if (and (size-of/shape-eligible? env t) (size-of/defaulted? env t))
                (first (size-of/mk-size-of-instances env t))
                env))
            env ["PUnit" "Bool" "Option" "Sum" "PSum" "Except" "Prod" "PProd" "Subtype" "Sigma" "PSigma"
                 "Fin" "Ordering" "PLift" "ULift" "Int"])))

(defn derive-sizeof
  "wf-derive-sizeof!: T._sizeOf_1, T._sizeOf_inst and the C.sizeOf_spec theorems for t's
  block, or env unchanged for an unsupported shape.  A failure throws."
  [env t]
  (if (and (size-of/shape-eligible? env t) (size-of/block-supported? env t))
    (first (size-of/mk-size-of-instances env t))
    env))

(defn define
  "define-inductive, then derive-sizeof, as Ansatz's a/inductive."
  [env level-params num-params types]
  (derive-sizeof (s/define-inductive env level-params num-params types) (str (ffirst types))))

(defn size-of [t inst x] (ap (c "SizeOf.sizeOf" l1) t inst x))

(defn summands
  "The summands of a left-nested 1 + a + b + …."
  [x]
  (let [[h as] (e/get-app-fn-args x)]
    (if (and (e/const? h) (= "HAdd.hAdd" (str (e/const-name h))))
      (conj (summands (nth as 4)) (nth as 5))
      [x])))
