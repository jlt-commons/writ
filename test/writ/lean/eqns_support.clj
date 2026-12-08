(ns writ.lean.eqns-support
  "Helpers for the definition and equation tests: a session on Init (the
  front end's env atom reset around a test), name realization as Lean's
  #check resolves a reserved equation name, and evaluation by the kernel in
  place of Ansatz's compiled functions (writ has no code generation: a
  definition computes by kernel reduction, checked with Eq.refl).

  Ported from the helpers of Ansatz's test/ansatz/structural_eqns_test.clj
  and elab/structural_test.clj (Apache 2.0).  See NOTICE."
  (:require [writ.lean.elab.eqns :as elab-eqns]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.elaborate :as elaborate]
            [writ.lean.test-env :as test-env]))

(defn env [] @state/lean-env)

(defn with-init-session
  "A fixture: f run with the session env reset to Init, restored afterwards."
  [f]
  (let [saved @state/lean-env]
    (try (reset! state/lean-env @test-env/env)
         (f)
         (finally (reset! state/lean-env saved)))))

(defn defined
  "The declaration n if it exists (no realization)."
  [n]
  (env/lookup (env) (name/from-string (str n))))

(defn realize!
  "The declaration n in the session env, a reserved equation name realized
  first (Ansatz's realize-const!, Lean's realizeGlobalConstNoOverload).  nil
  when there is no such declaration."
  [n]
  (let [s (str n)]
    (or (defined s)
        (do (swap! state/lean-env #(or (:env (elab-eqns/realize-reserved-name* % s)) %))
            (defined s)))))

(defn c [s & levels] (e/const' (name/from-string s) (vec levels)))
(def nat (c "Nat"))
(def l1 (lvl/succ lvl/zero))

(defn nat-list
  "The List Nat of the naturals xs."
  [xs]
  (reduce (fn [acc x] (e/app* (c "List.cons" lvl/zero) nat (e/lit-nat x) acc))
          (e/app (c "List.nil" lvl/zero) nat)
          (reverse xs)))

(defn term
  "A closed kernel term for a test value: a natural, a boolean, a list of
  naturals (a Clojure list), a type name (a symbol) or a term."
  [x]
  (cond (integer? x) (e/lit-nat x)
        (true? x) (c "Bool.true")
        (false? x) (c "Bool.false")
        (symbol? x) (c (str x))
        (seq? x) (nat-list x)
        :else x))

(defn evals-to?
  "Does the kernel reduce (f args...) to result, of type ret?  Checked as the
  theorem f args = result proved by Eq.refl."
  [f ret args result]
  (let [lhs (apply e/app* (c (str f)) (map term args))
        ret (term ret)]
    (env/verifies? (env) (e/app* (c "Eq" l1) ret lhs (term result))
                   (e/app* (c "Eq.refl" l1) ret (term result)))))

(defn rfl?
  "Does the closed equation stmt (surface syntax, `(= T a b)`) hold by
  reflexivity, the kernel reducing a and b to one term?  Stands in for
  Ansatz's runs of a compiled function ((= v (f args...)) on its Clojure
  Var): the statement is elaborated and Eq.refl checked by the kernel.
  Where Ansatz proves a theorem by (rfl), the tests run the tactic."
  [stmt]
  (let [t (elaborate/elaborate (env) stmt)
        [h [ty _ b]] (e/get-app-fn-args t)]
    (and (e/const? h) (= "Eq" (str (e/const-name h)))
         (env/verifies? (env) t (e/app* (e/const' (name/from-string "Eq.refl") (e/const-levels h)) ty b)))))
