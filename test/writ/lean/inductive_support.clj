(ns writ.lean.inductive-support
  "Helpers for the construction tests: terms built with named binders,
  and inductive types declared as Ansatz's frontend declares them (the
  kernel's add-inductive, then Lean's mkAuxConstructions), standing in
  for the elaborator the Ansatz tests use."
  (:require [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.meta.constructions.util :as u]
            [writ.lean.meta.constructions.cases-on :as cases-on]
            [writ.lean.meta.constructions.rec-on :as rec-on]
            [writ.lean.meta.constructions.ctor-idx :as ctor-idx]
            [writ.lean.meta.constructions.ctor-elim :as ctor-elim]
            [writ.lean.meta.constructions.no-confusion :as no-confusion]
            [writ.lean.meta.constructions.brec-on :as brec-on]
            [writ.lean.meta.constructions.indpred-below :as indpred-below]))

;; one context for every builder, so fvar ids never collide between nested binders
(def builder-ctx (u/context (env/empty-env)))

(defn n [s] (name/from-string s))
(defn c
  ([s] (e/const' (n s) []))
  ([s & levels] (e/const' (n s) (vec levels))))
(defn ap [f & args] (reduce e/app f args))
(def l1 (lvl/succ lvl/zero))
(def prop (e/sort' lvl/zero))
(def type0 (e/sort' l1))
(def nat (c "Nat"))

(defn- info [s]
  (let [m (meta s)]
    (cond (:implicit m) :implicit
          (:inst m) :inst-implicit
          (:strict m) :strict-implicit
          :else :default)))

(defn- binder [mk binds body]
  (let [pairs (partition 2 binds)]
    `(let [~@(mapcat (fn [[s t]] [s `(u/local-decl builder-ctx ~(str s) ~t ~(info s))]) pairs)]
       (~mk builder-ctx ~(mapv first pairs) ~body))))

(defmacro pi
  "(pi [x T, ^:implicit y U] body): a forall over named binders."
  [binds body]
  (binder `u/mk-forall-fvars binds body))

(defmacro fun
  "(fun [x T] body): a lambda over named binders."
  [binds body]
  (binder `u/mk-lambda-fvars binds body))

(defn arrow [a b] (e/arrow a b))

(defn eq [t a b] (ap (c "Eq" l1) t a b))

(defn lookup [env s] (env/lookup env (n s)))

(defn binder-infos [t]
  (loop [t t acc []] (if (e/forall? t) (recur (e/forall-body t) (conj acc (e/forall-info t))) acc)))

(defn conclusion [t] (if (e/forall? t) (recur (e/forall-body t)) t))

(defn strip-lams [v] (if (e/lam? v) (recur (e/lam-body v)) v))

;; --- declaring inductives ----------------------------------------------------------------

(defn aux-constructions
  "Lean Elab/MutualInductive.lean mkAuxConstructions as Ansatz's
  ansatz.inductive runs it: every type's casesOn, recOn, ctorIdx, ctorElim,
  noConfusion and below, then every brecOn, then IndPredBelow.mkBelow."
  [env names]
  (let [has? #(some? (lookup env %))
        env (reduce (fn [env t]
                      (cond-> env
                        (has? "PUnit") (cases-on/mk-cases-on t)
                        true (rec-on/mk-rec-on t)
                        (has? "Nat") (ctor-idx/mk-ctor-idx t)
                        (has? "Nat") (ctor-elim/mk-ctor-elim t)
                        (and (has? "PUnit") (has? "Eq") (has? "HEq")) (no-confusion/mk-no-confusion t)
                        (and (has? "PUnit") (has? "Prod")) (brec-on/mk-below t)))
                    env names)
        env (if (and (has? "PUnit") (has? "Prod")) (reduce brec-on/mk-brec-on env names) env)]
    (indpred-below/mk-below env (first names))))

(defn define-inductive
  "env with the inductive block admitted by the kernel and its auxiliary
  constructions added.  types is [[name type [[ctor-name ctor-type] ...]] ...]."
  [env level-params num-params types]
  (let [env (env/add-inductive env (env/mk-inductive-decl level-params num-params false types))]
    (aux-constructions env (mapv (comp str first) types))))

(defn rename-expr
  "x with every constant (and projection) name passed through rename, a
  string function."
  [x rename]
  (letfn [(go [x]
            (case (e/tag x)
              :const (e/const' (n (rename (str (e/const-name x)))) (e/const-levels x))
              :app (e/app (go (e/app-fn x)) (go (e/app-arg x)))
              :lam (e/lam (e/lam-name x) (go (e/lam-type x)) (go (e/lam-body x)) (e/lam-info x))
              :forall (e/forall' (e/forall-name x) (go (e/forall-type x)) (go (e/forall-body x)) (e/forall-info x))
              :let (e/let' (e/let-name x) (go (e/let-type x)) (go (e/let-value x)) (go (e/let-body x)))
              :proj (e/proj (n (rename (str (e/proj-type-name x)))) (e/proj-idx x) (go (e/proj-struct x)))
              :mdata (go (e/mdata-expr x))
              x))]
    (go x)))

(defn copy-inductive
  "The block of type-name in env redeclared under renamed names (the
  kernel's add-inductive input, as a frontend would give it), with its
  auxiliary constructions."
  [base env type-name rename]
  (let [ind (lookup env type-name)
        types (mapv (fn [t]
                      (let [ti (env/lookup env t)]
                        [(rename (str t)) (rename-expr (:type ti) rename)
                         (mapv (fn [k] [(rename (str k)) (rename-expr (:type (env/lookup env k)) rename)])
                               (:ctors ti))]))
                    (:all ind))]
    (define-inductive base (:level-params ind) (:num-params ind) types)))
