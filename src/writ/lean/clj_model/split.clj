(ns writ.lean.clj-model.split
  "A conformance proof by kernel evaluation, split where it is stuck.

   A law's conformance statement `∀ p…, Option.isSome (Option.bind (law.clj (enc p)…) decBool)
   = true` (writ.lean.clj-model.boundary) is reduced by the kernel's whnf with its parameters
   free. Where the model's answer depends on a parameter the reduction stops at a decision it
   cannot take: a Bool (a `decide` on the parameter, a truthiness test) that is the major
   premise of a stuck match. The proof cases on that Bool, `Bool.casesOn` with the motive
   `fun s => S = s → C[s] = true`, C the reduced term with the decision abstracted, and goes on
   reducing each branch; the same decision met again in a branch is rewritten to the value the
   branch took (`Eq.mpr` over `congrArg`). A branch that reduces to `true` is closed by
   `Eq.refl`. Only the branches a reduction reaches are split, so a law whose hypothesis fails
   on a case costs one reduction (the default script's `simp` normalises every branch of every
   `if`, the dead ones included).

   The proof term is checked by the kernel against the statement boundary/define-modelled!
   made, like any other: this namespace is untrusted. It fails (throws) where a branch reduces
   to `false` (the decisions taken there contradict each other, which needs arithmetic), where
   the reduction is stuck on no Bool, or past its split budget; the caller then runs the
   default script."
  (:require [writ.kernel.expr :as k]
            [writ.kernel.tc :as ktc]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.clj-model.boundary :as b]))

(def max-steps
  "The most reductions one proof makes: a split or a rewrite of a decision taken above each
   cost one (quint's ballot takes about 1500)."
  4096)

(def ^:private one (lvl/succ lvl/zero))
(defn- const [s ls] (e/const' (name/from-string s) ls))
(def ^:private bool-t (const "Bool" []))
(def ^:private true-c (const "Bool.true" []))
(def ^:private false-c (const "Bool.false" []))

(defn- eq-bool [l r] (e/app* (const "Eq" [one]) bool-t l r))

(defn- head-name [x]
  (let [h (e/get-app-fn x)] (when (e/const? h) (name/->string (e/const-name h)))))

(defn- fail! [msg] (throw (ex-info (str "clj-model split: " msg) {::failed true})))

(defn- major-index
  "The position of the major premise of recursor application x, or nil."
  [env x]
  (let [h (e/get-app-fn x)]
    (when (e/const? h)
      (let [ci (env/lookup env (e/const-name h))]
        (when (= :rec (:kind ci))
          (+ (:num-params ci) (:num-motives ci) (:num-minors ci) (:num-indices ci)))))))

(defn- with-arg [x i v]
  (let [[h args] (e/get-app-fn-args x)] (apply e/app* h (assoc (vec args) i v))))

(defn- bool-typed? [tc x]
  (try (= "Bool" (head-name (ktc/whnf tc (ktc/infer-type tc x)))) (catch Throwable _ false)))

(defn- stuck-at
  "w is stuck (whnf). [E S]: E, defeq to w, with each stuck major premise down the chain
   replaced by its whnf; S the innermost stuck Bool on the chain (a Bool.rec's major, or a
   Bool projection of a stuck structure, as `decide` is), or no S."
  [tc env w]
  (let [i (major-index env w)]
    (cond
      (and i (< i (count (e/get-app-args w))))
      (let [m (nth (e/get-app-args w) i)
            [inner s] (stuck-at tc env (ktc/whnf tc m))]
        [(with-arg w i inner) (or s (when (= "Bool.rec" (head-name w)) m))])
      (e/proj? w)
      (let [[inner s] (stuck-at tc env (ktc/whnf tc (e/proj-struct w)))
            x (k/proj (e/proj-type-name w) (e/proj-idx w) inner)]
        [x (or s (when (bool-typed? tc x) x))])
      :else [w nil])))

(defn- replace-term [x s v]
  (k/replace x (fn [_ _] false) (fn [y _] (when (k/equal? y s false) v))))

(defn- local! [tc nm ty]
  (let [id (ktc/fresh-fvar-id! tc)] (ktc/add-local! tc id (name/from-string nm) ty) id))

(defn- solve
  "A proof of `lhs = true` (lhs with the parameters free in tc); `known` maps each decision
   split above to [h v], h : S = v."
  [tc env lhs known budget deadline]
  (when (neg? (swap! budget dec)) (fail! "past the step budget"))
  (when (and deadline (> (System/nanoTime) deadline))
    (throw (ex-info "the proof's time budget ran out" {:kind :writ.lean/budget})))
  (let [w (ktc/whnf tc lhs)]
    (case (head-name w)
      "Bool.true" (e/app* (const "Eq.refl" [one]) bool-t true-c)
      "Bool.false" (fail! "a branch reduces to false")
      (let [[E s] (stuck-at tc env w)
            _ (when-not s (fail! "stuck on no Bool"))
            z (local! tc "s" bool-t)
            body (k/abstract1 (replace-term E s (e/fvar z)) z)   ;; C, bvar 0 for the decision
            at (fn [v] (k/instantiate1 body v))
            goal (eq-bool body true-c)]                            ;; C = true, over bvar 0
        (if-let [[h v] (some (fn [[t hv]] (when (k/equal? t s false) hv)) known)]
          ;; decided above: C[s] = true from C[v] = true and h : s = v
          (e/app* (const "Eq.mpr" [lvl/zero]) (eq-bool (at s) true-c) (eq-bool (at v) true-c)
                  (e/app* (const "congrArg" [one one]) bool-t (e/sort' lvl/zero) s v
                          (e/lam (name/from-string "s") bool-t goal :default) h)
                  (solve tc env (at v) known budget deadline))
          (let [branch (fn [v]
                         (let [hty (eq-bool s v)
                               h (local! tc "h" hty)
                               p (solve tc env (at v) (assoc known s [(e/fvar h) v]) budget deadline)]
                           (e/lam (name/from-string "h") hty (k/abstract1 p h) :default)))
                motive (e/lam (name/from-string "s") bool-t
                              (e/arrow (eq-bool s (e/bvar 0)) (k/lift goal 1 0)) :default)]
            (e/app* (const "Bool.casesOn" [lvl/zero]) motive s (branch false-c) (branch true-c)
                    (e/app* (const "Eq.refl" [one]) bool-t s))))))))

(defn proof
  "A proof term of `goal` (`∀ p…, lhs = true`, closed), or throws."
  [env goal & [{:keys [steps deadline] :or {steps max-steps}}]]
  (let [tc (ktc/mk-tc env)
        [body binders] (loop [t goal bs []]
                         (if (e/forall? t)
                           (let [id (local! tc (str (e/forall-name t)) (e/forall-type t))]
                             (recur (e/instantiate1 (e/forall-body t) (e/fvar id))
                                    (conj bs [id (e/forall-name t) (e/forall-type t)])))
                           [t bs]))
        [_ args] (e/get-app-fn-args body)
        _ (when-not (and (= "Eq" (head-name body)) (= 3 (count args)) (= "Bool.true" (head-name (nth args 2))))
            (fail! "not a statement `… = true`"))
        p (solve tc env (nth args 1) {} (atom steps) deadline)]
    (reduce (fn [p [id nm ty]] (e/lam nm ty (k/abstract1 p id) :default)) p (reverse binders))))

(defn check-split-conforms!
  "Admit `f.conforms` with a `proof` the kernel checks; mark f :proved. Throws when no proof is
   found or the kernel rejects it."
  [f]
  (let [{:keys [pairs statement] :as i} (b/info f)
        goal (:type-ansatz (a/elab-signature (a/env) pairs statement))
        p (proof (a/env) goal {:deadline config/*deadline*})]
    (swap! state/lean-env env/check-constant (env/mk-thm (name/from-string (str f ".conforms")) [] goal p))
    (reset! (:status i) :proved)
    :proved))
