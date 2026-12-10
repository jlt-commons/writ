(ns writ.lean.env
  "The environment API the meta layer is written against: Ansatz's
  ansatz.kernel.env over writ.kernel.env's declaration maps.  Declarations
  are built here and admitted only through the kernel: check-constant is
  writ.kernel.tc/add-decl and add-inductive is
  writ.kernel.inductive/add-declaration.

  Environment extensions (Lean's EnvironmentExtension: instance tables,
  reducibility attributes, unification hints) are kept in the env map
  under :extensions, which the kernel never reads.

  Ported from Ansatz's src/ansatz/kernel/env.clj (Apache 2.0).  See
  NOTICE."
  (:require [writ.kernel.env :as kenv]
            [writ.kernel.inductive :as ind]
            [writ.kernel.reduce :as kr]
            [writ.kernel.tc :as ktc]))

;; --- declarations --------------------------------------------------------------------

(defn- hints->writ [h]
  (cond (#{:opaque :abbrev} h) h
        (and (map? h) (integer? (:regular h)) (<= 0 (:regular h))) (long (:regular h))
        (integer? h) (long h)
        :else (throw (ex-info "invalid reducibility hints" {:hints h}))))

(defn mk-axiom [nm level-params type & {:keys [unsafe?]}]
  {:kind :axiom :name nm :level-params (vec level-params) :type type :unsafe? (boolean unsafe?)})

(defn mk-def [nm level-params type value & {:keys [hints safety all] :or {hints :opaque safety :safe}}]
  (when-not (#{:safe :unsafe :partial} safety)
    (throw (ex-info "unknown definition safety" {:name nm :safety safety})))
  {:kind :def :name nm :level-params (vec level-params) :type type :value value
   :hints (hints->writ hints) :safety safety :all (vec (or all [nm]))})

(defn mk-thm [nm level-params type value & {:keys [all]}]
  {:kind :thm :name nm :level-params (vec level-params) :type type :value value :all (vec (or all [nm]))})

(defn mk-opaque [nm level-params type value & {:keys [all unsafe?]}]
  {:kind :opaque :name nm :level-params (vec level-params) :type type :value value
   :all (vec (or all [nm])) :unsafe? (boolean unsafe?)})

(defn mk-inductive-decl
  "Lean's inductive_decl: universe parameters, the number of parameters,
  the safety flag, and the types [[name type [[ctor-name ctor-type] ...]] ...]
  (names may be strings)."
  [level-params num-params unsafe? types]
  (let [nm #(if (instance? writ.kernel.name.Name %) % (writ.kernel.name/from-string (str %)))]
    {:lparams (vec level-params) :nparams num-params :unsafe? (boolean unsafe?)
     :types (mapv (fn [[t-name t-type ctors]]
                    {:name (nm t-name) :type t-type
                     :ctors (mapv (fn [[c-name c-type]] {:name (nm c-name) :type c-type}) ctors)})
                  types)}))

;; --- the environment ---------------------------------------------------------------

(defn empty-env [] kenv/empty-env)
(defn lookup [env nm] (kenv/lookup env nm))
(defn lookup! [env nm] (kenv/lookup! env nm))
(defn all-constants [env] (vals (:constants env)))
(defn enable-quot [env] (kenv/enable-quot env))
(defn quot-enabled? [env] (kenv/quot-enabled? env))

(defn check-constant
  "env with ci checked by the kernel and added."
  ([env ci] (ktc/add-decl env ci))
  ([env ci fuel] (ktc/add-decl env ci {:fuel fuel})))

(defn add-inductive
  "env with the inductive declaration decl admitted by the kernel."
  ([env decl] (ind/add-declaration env decl))
  ([env decl fuel] (ind/add-declaration env decl {:fuel fuel})))

(defn verifies?
  "Does proof kernel-check as a proof of the closed goal?"
  [env goal proof]
  (boolean
   (and (some? goal) (some? proof)
        (try (check-constant env (mk-thm (writ.kernel.name/from-string "__verifies_chk__") [] goal proof))
             true
             (catch Exception _ false)))))

;; --- declaration accessors -------------------------------------------------------------

(defn ci-name [ci] (:name ci))
(defn ci-type [ci] (:type ci))
(defn ci-level-params [ci] (vec (:level-params ci)))
(defn ci-value [ci] (:value ci))
(defn get-value "The value delta unfolds: definitions and theorems only." [ci]
  (when (#{:def :thm} (:kind ci)) (:value ci)))
(defn hints-code "-1 opaque, -2 abbrev, else the regular height." ^long [ci] (kr/hints-code ci))
(defn get-reducibility-hints [ci]
  (case (:kind ci)
    :def (let [h (:hints ci)] (if (integer? h) {:regular h} (or h :opaque)))
    (:thm :opaque) :opaque
    nil))

(defn def? [ci] (= :def (:kind ci)))
(defn thm? [ci] (= :thm (:kind ci)))
(defn axiom? [ci] (= :axiom (:kind ci)))
(defn opaque? [ci] (= :opaque (:kind ci)))
(defn induct? [ci] (= :induct (:kind ci)))
(defn ctor? [ci] (= :ctor (:kind ci)))
(defn recursor? [ci] (= :rec (:kind ci)))
(defn quot? [ci] (= :quot (:kind ci)))
(defn unsafe-ci? "Lean's ConstantInfo.isUnsafe." [ci]
  (boolean (or (:unsafe? ci) (= :unsafe (:safety ci)))))
(defn safety-code "Ansatz's safety byte: 0 safe, 1 unsafe, 2 partial." ^long [ci]
  (case (:safety ci) :unsafe 1 :partial 2 0))

;; --- extensions ------------------------------------------------------------------------

(defn get-extension
  ([env k] (get-in env [:extensions k]))
  ([env k default] (get-in env [:extensions k] default)))

(defn with-extension [env k v] (assoc-in env [:extensions k] v))

(defn update-extension [env k default f & args]
  (assoc-in env [:extensions k] (apply f (get-in env [:extensions k] default) args)))

;; --- data derived from an env ------------------------------------------------------------

(def ^:private derived-stores
  "Recently used envs with their derived-data stores, newest first: [[env maps] ...], maps a
  ConcurrentHashMap from store name to store."
  (atom []))

(def ^:private max-derived-stores 8)

(defn- env-maps
  "env's ConcurrentHashMap of stores. An env is immutable and stores are found by identity, so
  whatever is put in them is a function of this env alone and is never seen by another env, even
  one equal to it."
  ^java.util.concurrent.ConcurrentHashMap [env]
  (let [stores @derived-stores
        [e maps] (first stores)]
    (if (identical? e env)
      maps
      (locking derived-stores
        (let [stores @derived-stores
              entry (or (some (fn [entry] (when (identical? (first entry) env) entry)) stores)
                        [env (java.util.concurrent.ConcurrentHashMap.)])]
          (reset! derived-stores
                  (into [entry] (comp (remove (fn [[e]] (identical? e env))) (take (dec max-derived-stores)))
                        stores))
          (second entry))))))

(defn- derived-store
  "The mutable map named k holding data derived from env, created by (mk) on first use."
  ^java.util.Map [env k mk]
  (let [maps (env-maps env)]
    (or (.get maps k)
        (let [m (mk)] (or (.putIfAbsent maps k m) m)))))

(def ^:private nil-value (Object.))

(defn memo
  "(f) cached under key in env's store k, a map compared by = on keys. f must compute from env
  (and key) alone; nothing is cached when it throws."
  [env k key f]
  (let [^java.util.concurrent.ConcurrentHashMap m
        (derived-store env k #(java.util.concurrent.ConcurrentHashMap.))
        v (.get m key)]
    (cond (nil? v) (let [r (f)] (.put m key (if (nil? r) nil-value r)) r)
          (identical? v nil-value) nil
          :else v)))

(defn identity-store
  "env's store k compared by identity on keys (a java.util.IdentityHashMap); callers lock it."
  ^java.util.Map [env k]
  (derived-store env k #(java.util.IdentityHashMap.)))
