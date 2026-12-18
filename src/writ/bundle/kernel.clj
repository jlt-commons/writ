(ns writ.bundle.kernel
  "Re-checking a bundle's kernel evidence: the theorems that some of its laws hold of the
  Clojure model, admitted again by writ's kernel.

  A bundle's :kernel section is {:export s :laws [{:law name :theorems [{:name :model
  :codecs [enc …]}]}]}: `s` a lean4export NDJSON export of the theorems and every
  declaration beyond Init they use, and per law the theorems of its cases. verify reads the
  export with writ.kernel.export, admits each item on top of Init with writ.kernel (the
  definitions are type-checked and the proofs checked again; nothing is taken from the
  export unchecked), and then holds each theorem to:

    - its statement is exactly the conformance statement of its model and codecs,
        ∀ (x₁ : T₁) … (xₙ : Tₙ), Option.isSome (Option.bind (model (enc₁ x₁) … (encₙ xₙ))
                                                  CljM.decBool) = true
      with Tᵢ the domain of encᵢ: the model answers `some true` on every input. An encᵢ
      maps into CljM.V, or, for a law over fns, into the model's function sort CljM.V → … →
      Option CljM.V (Tᵢ then a Lean function type: every function of it is covered);
    - the theorem, the model and the codecs are declarations of the export, not of Init;
    - the theorem rests on no axiom but propext, Quot.sound and Classical.choice, and the
      export declares no axiom, no quotient, no unsafe or partial definition.

  What this does not check: that the model definitions in the export are the law and the
  code they were translated from. That rests on writ's translator and the model of Clojure
  being faithful to Jolt (tested, not proved), and is re-established only by checking the
  spec again from its sources."
  (:require [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.export :as export]
            [writ.kernel.inductive :as ind]
            [writ.kernel.init-env :as init-env]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n])
  (:import [java.io StringReader]
           [java.util IdentityHashMap]))

(def allowed-axioms
  "The axioms a kernel-checked law may rest on."
  #{"propext" "Quot.sound" "Classical.choice"})

(defn- refuse [error detail] {:ok false :error error :detail detail})

(defn- nm [s] (n/from-string s))
(defn- c [s & levels] (e/const (nm s) (vec levels)))
(def ^:private l1 (l/succ l/zero))

(defn- unsafe-item?
  "Is export item it one a checked law may not rest on?"
  [it]
  (case (:kind it)
    (:axiom :quot :mutual-defs) true
    :inductive-group (boolean (some :unsafe? (concat (:types it) (:ctors it) (:recs it))))
    :def (not= :safe (:safety it))
    :opaque (boolean (:unsafe? it))
    false))

(defn- item-names [it]
  (if (= :inductive-group (:kind it))
    (map :name (concat (:types it) (:ctors it) (:recs it)))
    [(:name it)]))

(defn- admit
  "Init with the export's items admitted, and the names the export declared; or a refusal."
  [base text]
  (let [items (vec (export/read-declarations (StringReader. text)))]
    (if-let [bad (first (filter unsafe-item? items))]
      (refuse :kernel-unsafe-declaration {:kind (:kind bad) :names (mapv str (item-names bad))})
      {:ok true
       :env (reduce ind/add-item base items)
       :declared (set (mapcat item-names items))})))

(defn- model-sort?
  "Is t the model's value sort `CljM.V`, or its function sort `CljM.V → … → Option CljM.V`
  (one or more arguments: the codec of a law's fn binder encodes a Lean function as a
  model function)?"
  [t]
  (let [v (c "CljM.V")]
    (or (= v t)
        (loop [t t k 0]
          (if (e/pi? t)
            (and (= v (e/binder-type t)) (recur (e/binder-body t) (inc k)))
            (and (pos? k) (= t (e/app (c "Option" l/zero) v))))))))

(defn- expected-statement
  "The conformance statement of model over codecs encs, or nil when a codec is not a
  function into CljM.V or into the model's function sort."
  [env model encs]
  (let [v (c "CljM.V")
        doms (mapv (fn [enc]
                     (let [t (:type (env/lookup env enc))]
                       (when (and t (e/pi? t) (model-sort? (e/binder-body t)))
                         (e/binder-type t))))
                   encs)]
    (when (every? some? doms)
      (let [k (count encs)
            call (reduce (fn [f [i enc]] (e/app f (e/app (e/const enc []) (e/bvar (- k 1 i)))))
                         (e/const model [])
                         (map-indexed vector encs))
            body (e/app (e/app (e/app (c "Eq" l1) (c "Bool"))
                               (e/app (e/app (c "Option.isSome" l/zero) (c "Bool"))
                                      (-> (c "Option.bind" l/zero l/zero)
                                          (e/app v) (e/app (c "Bool")) (e/app call) (e/app (c "CljM.decBool")))))
                        (c "Bool.true"))]
        {:doms doms :body body}))))

(defn- statement-matches?
  "Is type the statement {:doms :body}: binders of those domains (any names) over body?"
  [type {:keys [doms body]}]
  (loop [t type [d & ds :as all] doms]
    (if (empty? all)
      (= t body)
      (and (e/pi? t) (= d (e/binder-type t)) (recur (e/binder-body t) ds)))))

(defn- axioms-of
  "The axioms constant nm of env rests on."
  [env nm]
  (let [seen (java.util.HashSet.) axioms (java.util.TreeSet.) exprs (IdentityHashMap.)]
    (letfn [(const [x]
              (when (.add seen x)
                (let [ci (env/lookup! env x)]
                  (when (= :axiom (:kind ci)) (.add axioms (str x)))
                  (expr (:type ci))
                  (some-> (:value ci) expr)
                  (doseq [r (:rules ci)] (expr (:rhs r)))
                  (when (= :ctor (:kind ci)) (const (:induct ci)))
                  (when (= :induct (:kind ci)) (doseq [k (:ctors ci)] (const k))))))
            (expr [x]
              (when-not (.containsKey exprs x)
                (.put exprs x true)
                (cond
                  (e/const? x) (const (e/const-name x))
                  (e/app? x) (do (expr (e/app-fn x)) (expr (e/app-arg x)))
                  (or (e/lam? x) (e/pi? x)) (do (expr (e/binder-type x)) (expr (e/binder-body x)))
                  (e/let? x) (do (expr (e/let-type x)) (expr (e/let-value x)) (expr (e/let-body x)))
                  (e/mdata? x) (expr (e/mdata-expr x))
                  (e/proj? x) (expr (e/proj-struct x)))))]
      (const nm)
      (vec axioms))))

(defn- check-theorem
  "nil when theorem entry t is a checked conformance theorem of the export, else a refusal."
  [env declared law {:keys [name model codecs]}]
  (let [thm (when (string? name) (nm name))
        model (when (string? model) (nm model))
        encs (when (and (vector? codecs) (every? string? codecs)) (mapv nm codecs))
        ci (when thm (env/lookup env thm))
        why (fn [s] (refuse :kernel-statement-rejected {:law law :theorem name :why s}))]
    (cond
      (not (and thm model encs)) (why "a theorem entry needs :name, :model and :codecs")
      (not (and ci (= :thm (:kind ci)) (empty? (:level-params ci)))) (why "no such theorem in the export")
      (not (every? declared (into [thm model] encs))) (why "the theorem, its model and codecs must be declared by the export")
      (not (= :def (:kind (env/lookup env model)))) (why "the model is not a definition")
      :else
      (let [st (expected-statement env model encs)]
        (cond
          (nil? st) (why "a codec is not a function into CljM.V or the model's function sort")
          (not (statement-matches? (:type ci) st)) (why "the theorem does not state the model's conformance")
          :else
          (let [bad (remove allowed-axioms (axioms-of env thm))]
            (when (seq bad)
              (refuse :kernel-axioms {:law law :theorem name :axioms (vec bad)}))))))))

(defn verify
  "Check a bundle's :kernel section on top of Init. {:ok true :kernel-checked [law …]} or
  {:ok false :error k :detail d}. laws is the set of the bundle's law names. A law whose
  entry says what its check assumed (:assumes, a string: writ.lean.clj-model.laws checks a
  law over an open record's other entries taken plain) is in :kernel-assumes {law text}: its
  model states the assumption as a hypothesis, which, like the rest of the model, this does
  not check against the law."
  [{:keys [export laws]} bundle-laws]
  (cond
    (not (and (string? export) (vector? laws) (every? #(and (map? %) (symbol? (:law %))
                                                          (vector? (:theorems %)) (seq (:theorems %)))
                                                    laws)))
    (refuse :invalid-kernel-section {})

    (not-every? #(contains? bundle-laws (:law %)) laws)
    (refuse :kernel-unknown-law {:laws (vec (remove bundle-laws (map :law laws)))})

    :else
    (let [admitted (try (admit @init-env/env export)
                        (catch Exception ex
                          (refuse :kernel-rejected {:message (ex-message ex)
                                                    :kernel/error (:kernel/error (ex-data ex))})))]
      (if-not (:ok admitted)
        admitted
        (or (some (fn [{:keys [law theorems]}]
                    (some #(check-theorem (:env admitted) (:declared admitted) law %) theorems))
                  laws)
            (cond-> {:ok true :kernel-checked (mapv :law laws)}
              (some :assumes laws) (assoc :kernel-assumes (into {} (keep (fn [{:keys [law assumes]}]
                                                                           (when (string? assumes) [law assumes])))
                                                                     laws))))))))
