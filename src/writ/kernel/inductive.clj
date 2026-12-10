(ns writ.kernel.inductive
  "Admission of (mutual, nested) inductive declarations, as Lean's kernel
  does it (environment::add_inductive in inductive.cpp).

  add-inductive takes an exported inductive group ({:kind :inductive-group
  :types :ctors :recs}, as writ.kernel.export reads it) and trusts none of
  its metadata.  The inductive records give each type and the order of its
  constructors, the constructor records give the constructor types; from
  that declaration the kernel generates every constant of the block --
  types, constructors, recursors with their rules, the auxiliary recursors
  of a nested declaration -- and then requires each exported record to
  equal its generated counterpart (every field, the type and the rules,
  under Lean's structural equality, universe parameters matched by
  position).  The environment returned holds the generated constants.

  The steps are Lean's: closedness and the reserved `_nested` prefix,
  uniform occurrences of the declared types, nested elimination (each
  nested occurrence `I Ds` becomes an auxiliary type of a larger mutual
  block), add_inductive_fn on that block (types, constructors and
  positivity, universe constraints on fields, elimination level, K-target,
  recursors and a type-preservation check of every computation rule), and
  for a nested declaration the translation back with a re-check of
  everything it rewrote.

  Ported from Ansatz's kernel (src-java/ansatz/kernel/AddInductive.java,
  ElimNested.java, InductiveImport.java, Apache 2.0), itself a
  reimplementation of Lean 4's kernel (inductive.cpp, Apache 2.0,
  Microsoft Corporation).  See NOTICE."
  (:require [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.primitive :as prim]
            [writ.kernel.reduce :as r :refer [kernel-error expr-eq?]]
            [writ.kernel.tc :as tc])
  (:import [java.util ArrayList HashSet IdentityHashMap]))

(set! *warn-on-reflection* true)

(def ^:private nested-prefix (n/from-string "_nested"))
(def ^:private opt-param (n/from-string "optParam"))
(def ^:private auto-param (n/from-string "autoParam"))

(defn rec-name [ind] (n/mk-str ind "rec"))

(defn- err [kind msg & {:as data}] (throw (kernel-error kind msg (or data {}))))

;; --- expression walks (Lean's find_fn, for_each_fn, replace_fn) ---------------------------

(defn- children [x]
  (case (int (e/tag x))
    3 [(e/app-fn x) (e/app-arg x)]
    (4 5) [(e/binder-type x) (e/binder-body x)]
    6 [(e/let-type x) (e/let-value x) (e/let-body x)]
    (9 10) [(e/o1 x)]
    nil))

(defn- find?
  "Does some subterm of x satisfy p?  Shared subterms are visited once."
  [x p]
  (let [seen (IdentityHashMap.)]
    (loop [todo (list x)]
      (if-let [[y & more] (seq todo)]
        (cond (.containsKey seen y) (recur more)
              (p y) true
              :else (do (.put seen y true) (recur (into more (children y)))))
        false))))

(defn- for-each-offset!
  "Visit x's subterms with their binder depth; f answering false skips a
  subterm's children."
  [x f]
  (let [seen (IdentityHashMap.)]
    (letfn [(go [y ^long off]
              (let [^HashSet s (or (.get seen y) (let [s (HashSet.)] (.put seen y s) s))]
                (when (and (.add s off) (f y off))
                  (case (int (e/tag y))
                    3 (do (go (e/app-fn y) off) (go (e/app-arg y) off))
                    (4 5) (do (go (e/binder-type y) off) (go (e/binder-body y) (inc off)))
                    6 (do (go (e/let-type y) off) (go (e/let-value y) off) (go (e/let-body y) (inc off)))
                    (9 10) (go (e/o1 y) off)
                    nil))))]
      (go x 0))))

(defn- replace-terms
  "x with each subterm for which f gives a value replaced by it (and not
  descended into).  Memoised by identity, binder depth ignored."
  [x f]
  (let [cache (IdentityHashMap.)]
    (letfn [(go [y]
              (or (.get cache y)
                  (let [res (or (f y)
                                (case (int (e/tag y))
                                  3 (e/update-app y (go (e/app-fn y)) (go (e/app-arg y)))
                                  (4 5) (e/update-binder y (go (e/binder-type y)) (go (e/binder-body y)))
                                  6 (e/update-let y (go (e/let-type y)) (go (e/let-value y)) (go (e/let-body y)))
                                  9 (e/update-mdata y (go (e/mdata-expr y)))
                                  10 (e/update-proj y (go (e/proj-struct y)))
                                  y))]
                    (.put cache y res)
                    res)))]
      (go x))))

(defn- name-prefix? [p nm]
  (loop [q nm] (cond (nil? q) false (= q p) true (n/anonymous? q) false :else (recur (n/prefix q)))))

(defn- name-concat
  "Lean's name + name."
  [a b]
  (if (or (nil? b) (n/anonymous? b))
    a
    (let [p (name-concat a (n/prefix b))]
      (if (n/str? b) (n/mk-str p (n/string b)) (n/mk-num p (n/number b))))))

(defn- consume-type-annotations
  "Lean's consume_type_annotations: optParam, autoParam, outParam and
  semiOutParam stripped."
  [x]
  (let [f (e/get-app-fn x)]
    (if-not (e/const? f)
      x
      (let [c (e/const-name f), k (e/get-app-num-args x)]
        (cond (and (or (= c opt-param) (= c auto-param)) (== k 2)) (recur (e/app-arg (e/app-fn x)))
              (and (or (= c n/out-param) (= c n/semi-out-param)) (== k 1)) (recur (e/app-arg x))
              :else x)))))

(defn- explicit? [bi] (or (nil? bi) (= :default bi)))

(defn- loose-in-domain?
  "Lean's has_loose_bvars_in_domain(b, vidx, strict), with Ansatz's
  transitivity through implicit binders."
  [b ^long vidx]
  (loop [b b, vidx vidx]
    (cond (not (e/pi? b)) false
          (and (e/has-loose-bvar? (e/binder-type b) vidx)
               (or (explicit? (e/binder-info b)) (loose-in-domain? (e/binder-body b) 0))) true
          :else (recur (e/binder-body b) (inc vidx)))))

(defn- infer-implicit
  "Lean's infer_implicit(t, strict): a binder occurring in a later explicit
  domain becomes implicit."
  [t]
  (if-not (e/pi? t)
    t
    (let [body (infer-implicit (e/binder-body t))
          bi (if (and (explicit? (e/binder-info t)) (loose-in-domain? body 0)) :implicit (e/binder-info t))]
      (e/pi (e/binder-name t) (e/binder-type t) body bi))))

(defn- pi-arity ^long [t] (loop [t t, k 0] (if (e/pi? t) (recur (e/binder-body t) (inc k)) k)))

;; --- a local context for building declarations (Lean's local_ctx) -------------------------

(defn- mk-lctx [base] {:decls (volatile! {}) :order (volatile! []) :next (volatile! base)})

(defn- mk-local! [lctx nm type info]
  (let [id @(:next lctx)]
    (vswap! (:next lctx) inc)
    (vswap! (:decls lctx) assoc id {:name nm :type type :info (or info :default)})
    (vswap! (:order lctx) conj id)
    (e/fvar id)))

(defn- local-decl [lctx fv]
  (or (get @(:decls lctx) (e/fvar-id fv))
      (throw (IllegalStateException. (str "unknown local " fv)))))

(defn- mk-binding [lctx fvars body pi?]
  (let [ids (mapv e/fvar-id fvars), decls @(:decls lctx)]
    (loop [i (dec (count ids)), res (e/abstract-fvars body ids)]
      (if (neg? i)
        res
        (let [{:keys [name type info]} (get decls (nth ids i))
              dom (e/abstract-fvars type (subvec ids 0 i))]
          (recur (dec i) (if pi? (e/pi name dom res info) (e/lam name dom res info))))))))

(defn- mk-pi [lctx fvars body] (mk-binding lctx fvars body true))
(defn- mk-lambda [lctx fvars body] (mk-binding lctx fvars body false))

(defn- register-locals!
  "Register lctx's locals from position from on with checker t."
  [lctx t from]
  (let [order @(:order lctx), decls @(:decls lctx)]
    (doseq [id (subvec order from)]
      (let [{:keys [name type info]} (get decls id)]
        (tc/add-local! t id name type info)))))

;; --- one fuel budget across the checkers of an admission ----------------------------------

(defn- mk-budget [fuel unsafe?]
  {:cell (volatile! fuel) :safety (if unsafe? :unsafe :safe)})

(defn- next-tc [budget env lps]
  (tc/mk-tc env {:fuel-cell (:cell budget) :safety (:safety budget) :lparams lps}))

;; --- preflight ----------------------------------------------------------------------------

(defn- check-no-fvar!
  "Lean's check_no_metavar_no_fvar on a type or constructor of the block."
  [nm x]
  (when (e/has-mvar? x)
    (err :has-mvar (str "declaration has metavariables '" nm "'") :name nm))
  (when (e/has-fvar? x)
    (err :has-fvar (str "declaration has free variables '" nm "'") :name nm)))

(defn- check-no-nested-aux!
  "Lean's check_no_nested_aux: no constant or projection owner under _nested."
  [nm x]
  (when (find? x (fn [t] (or (and (e/const? t) (name-prefix? nested-prefix (e/const-name t)))
                             (and (e/proj? t) (name-prefix? nested-prefix (e/proj-struct-name t))))))
    (err :reserved-name (str "invalid declaration '" nm "', it uses the reserved prefix '" nested-prefix "'")
         :name nm)))

(defn- param-levels [d] (mapv l/param (:lparams d)))

(defn- check-uniform-ind-occs!
  "Lean's check_uniform_ind_occs: every occurrence of a declared type in a
  constructor type is applied to the block's universe levels and parameters."
  [d]
  (let [np (:nparams d), lvls (param-levels d), names (set (map :name (:types d)))]
    (doseq [t (:types d), c (:ctors t)]
      (for-each-offset!
       (:type c)
       (fn [x ^long off]
         (let [f (e/get-app-fn x)]
           (if-not (and (e/const? f) (contains? names (e/const-name f)))
             true
             (let [args (e/get-app-args x)]
               (if (> (count args) np)
                 true
                 (do (when-not (and (== (count args) np) (>= off np)
                                    (= (count lvls) (count (e/const-levels f)))
                                    (every? true? (map = lvls (e/const-levels f)))
                                    (every? (fn [i] (let [a (nth args i)]
                                                      (and (e/bvar? a) (== (e/bvar-idx a) (- off 1 i)))))
                                            (range np)))
                       (err :invalid-occurrence
                            (str "invalid occurrence of datatype '" (e/const-name f) "' being declared: it must be "
                                 "applied to the parameters and universe levels of the mutual declaration")
                            :name (e/const-name f)))
                     false))))))))))

;; --- nested elimination (Lean's elim_nested_inductive_fn) ----------------------------------

(defn- instantiate-lparams-of [x ps ls]
  (when-not (= (count ps) (count ls))
    (err :invalid-nested "invalid nested inductive datatype, incorrect number of universe levels"))
  (if (empty? ps) x (e/instantiate-lparams x (zipmap ps ls))))

(defn- instantiate-pi-params [x ^long k args]
  (loop [x x, i 0]
    (if (< i k)
      (do (when-not (e/pi? x) (err :invalid-nested "invalid nested inductive datatype, ill-formed declaration"))
          (recur (e/binder-body x) (inc i)))
      (e/instantiate-rev x (subvec args 0 k)))))

(defn- get-params [d type lctx]
  (loop [type type, i 0, out []]
    (if (< i (:nparams d))
      (do (when-not (e/pi? type)
            (err :num-params "invalid inductive datatype declaration, incorrect number of parameters"))
          (let [p (mk-local! lctx (e/binder-name type) (e/binder-type type) (e/binder-info type))]
            (recur (e/instantiate1 (e/binder-body type) p) (inc i) (conj out p))))
      [out type])))

(defn- elim-nested
  "Lean's elim_nested_inductive: {:decl the auxiliary declaration, :params,
  :params-lctx, :aux2nested [[aux-name nested-app] ...] in creation order}."
  [env d]
  (when (empty? (:types d))
    (err :invalid-inductive-block
         "invalid empty (mutual) inductive datatype declaration, it must contain at least one inductive type."))
  (let [params-lctx (mk-lctx (bit-shift-left 1 40))
        ctor-lctx (mk-lctx (bit-shift-left 1 41))
        [params _] (get-params d (:type (first (:types d))) params-lctx)
        lvls (param-levels d)
        nested-aux (volatile! [])                ; [[key aux-name] ...]
        new-types (ArrayList. ^java.util.Collection (vec (:types d)))
        next-idx (volatile! 1)
        new-type? (fn [nm] (some #(= nm (:name %)) new-types))
        param-ids (mapv e/fvar-id params)
        replace-params (fn [x as] (e/instantiate-rev (e/abstract-fvars x (mapv e/fvar-id as)) params))
        unique-name (fn [nm] (loop [] (let [r (n/append-after nm @next-idx)]
                                        (vswap! next-idx inc)
                                        (if (env/lookup env r) (recur) r))))
        aux-app (fn [aux as args from] (e/mk-apps (e/mk-apps (e/const aux lvls) as) (subvec args from)))
        nested-app (fn [x]
                     (when (e/app? x)
                       (let [f (e/get-app-fn x)]
                         (when (e/const? f)
                           (let [info (env/lookup env (e/const-name f)), args (e/get-app-args x)]
                             (when (and (= :induct (:kind info)) (<= (:num-params info) (count args)))
                               (let [ps (subvec args 0 (:num-params info))
                                     nested? (some (fn [a] (find? a #(and (e/const? %) (new-type? (e/const-name %))))) ps)]
                                 (when nested?
                                   (when (some #(pos? (e/loose-range %)) ps)
                                     (err :invalid-nested
                                          (str "invalid nested inductive datatype '" (e/const-name f)
                                               "', nested inductive datatypes parameters cannot contain local variables.")))
                                   info))))))))
        replace-if-nested
        (fn [as x]
          (when-let [ival (nested-app x)]
            (let [args (e/get-app-args x), f (e/get-app-fn x)
                  iname (e/const-name f), ilvls (e/const-levels f), inp (:num-params ival)
                  key (replace-params (e/mk-apps f (subvec args 0 inp)) as)]
              (if-let [[_ aux] (first (filter #(expr-eq? (first %) key) @nested-aux))]
                (aux-app aux as args inp)
                (let [result (volatile! nil)]
                  (doseq [jname (:all ival)]
                    (let [jinfo (env/lookup! env jname)
                          _ (when-not (= :induct (:kind jinfo))
                              (err :invalid-nested (str "invalid nested inductive datatype, '" jname "' is not an inductive type")))
                          aux-j (unique-name (name-concat nested-prefix jname))
                          j-as (e/mk-apps (e/const jname ilvls) (subvec args 0 inp))
                          aux-j-type (instantiate-pi-params (instantiate-lparams-of (:type jinfo) (:level-params jinfo) ilvls)
                                                            inp args)]
                      (vswap! nested-aux conj [(replace-params j-as as) aux-j])
                      (when (= jname iname) (vreset! result (aux-app aux-j as args inp)))
                      (let [ctors (mapv (fn [cn]
                                          (let [jc (env/lookup! env cn)
                                                t (instantiate-pi-params
                                                   (instantiate-lparams-of (:type jc) (:level-params jc) ilvls) inp args)]
                                            ;; still mentions J; fixed when this auxiliary type is processed
                                            {:name (n/replace-prefix cn jname aux-j) :type (mk-pi ctor-lctx as t)}))
                                        (:ctors jinfo))]
                        (.add new-types {:name aux-j :type (mk-pi ctor-lctx as aux-j-type) :ctors ctors}))))
                  @result)))))]
    (loop [q 0]
      (when (< q (.size new-types))
        (let [t (.get new-types q)
              ctors (mapv (fn [c]
                            ;; the parameters are made afresh per constructor, keeping its binder infos
                            (let [[as body] (get-params d (:type c) ctor-lctx)]
                              {:name (:name c)
                               :type (mk-pi ctor-lctx as (replace-terms body #(replace-if-nested as %)))}))
                          (:ctors t))]
          (.set new-types q (assoc t :ctors ctors))
          (recur (inc q)))))
    {:decl (assoc d :types (vec new-types))
     :params params
     :param-ids param-ids
     :params-lctx params-lctx
     :aux2nested (mapv (fn [[k aux]] [aux k]) @nested-aux)}))

(defn- nested-if-aux-ctor
  "Lean's get_nested_if_aux_constructor: [nested-app aux-type] of an
  auxiliary constructor, or nil."
  [res aux-env c]
  (let [info (env/lookup aux-env c)]
    (when (= :ctor (:kind info))
      (when-let [nested (get (:aux2nested-map res) (:induct info))]
        [nested (:induct info)]))))

(defn- restore-ctor-name [res aux-env c]
  (let [[nested aux] (or (nested-if-aux-ctor res aux-env c)
                         (err :invalid-nested (str "failed to restore nested inductive types, '" c
                                                   "' is not a constructor of an auxiliary type")))
        I (e/get-app-fn nested)]
    (when-not (e/const? I)
      (err :invalid-nested "failed to restore nested inductive types, nested occurrence is not an inductive type application"))
    (n/replace-prefix c aux (e/const-name I))))

(defn- restore
  "Lean's restore_nested: under the parameter binders, auxiliary types,
  constructors and recursors mapped back."
  [res x aux-env aux-rec-names]
  (let [lctx (mk-lctx (bit-shift-left 1 42))
        np (count (:params res))
        pi? (e/pi? x)
        [as x] (loop [x x, i 0, as []]
                 (if (< i np)
                   (do (when-not (or (e/pi? x) (e/lam? x))
                         (err :invalid-nested "failed to restore nested inductive types, fewer binders than parameters"))
                       (let [a (mk-local! lctx (e/binder-name x) (e/binder-type x) (e/binder-info x))]
                         (recur (e/instantiate1 (e/binder-body x) a) (inc i) (conj as a))))
                   [as x]))
        over-params (fn [nested] (e/instantiate-rev (e/abstract-fvars nested (:param-ids res)) as))
        aux2nested (:aux2nested-map res)
        x (replace-terms
           x
           (fn [t]
             (or (when (e/const? t)
                   (when-let [rn (get aux-rec-names (e/const-name t))] (e/const rn (e/const-levels t))))
                 (let [f (e/get-app-fn t)]
                   (when (e/const? f)
                     (if-let [nested (get aux2nested (e/const-name f))]
                       (let [args (e/get-app-args t)]
                         (when (< (count args) np)
                           (err :invalid-nested "failed to restore nested inductive types, auxiliary type is not applied to all parameters"))
                         (e/mk-apps (over-params nested) (subvec args np)))
                       (when-let [[nested aux] (nested-if-aux-ctor res aux-env (e/const-name f))]
                         (let [args (e/get-app-args t)]
                           (when (< (count args) np)
                             (err :invalid-nested "failed to restore nested inductive types, auxiliary constructor is not applied to all parameters"))
                           (let [new-nested (over-params nested), I (e/get-app-fn new-nested)]
                             (when-not (e/const? I)
                               (err :invalid-nested "failed to restore nested inductive types, nested occurrence is not an inductive type application"))
                             (-> (e/const (n/replace-prefix (e/const-name f) aux (e/const-name I)) (e/const-levels I))
                                 (e/mk-apps (e/get-app-args new-nested))
                                 (e/mk-apps (subvec args np))))))))))))]
    (if pi? (mk-pi lctx as x) (mk-lambda lctx as x))))

;; --- add_inductive_fn ---------------------------------------------------------------------

(defn- add-core
  "Lean's add_inductive_fn: check a declaration without nested occurrences
  and declare its types, constructors and recursors."
  [env0 d nnested budget]
  (let [env (volatile! env0)
        lparams (:lparams d)
        levels (param-levels d)
        np (:nparams d)
        unsafe? (:unsafe? d)
        types (:types d)
        ntypes (count types)
        nindices (int-array ntypes)
        ind-consts (mapv #(e/const (:name %) levels) types)
        ind-names (set (map :name types))
        params (volatile! [])
        lctx (mk-lctx 1)
        result-level (volatile! nil)
        not-zero? (volatile! false)
        elim-level (volatile! nil)
        k-target (volatile! false)
        rec-infos (volatile! [])
        tc-state (volatile! nil)          ; [tc env lps registered-count]
        ;; Lean's tc(): one checker per environment and universe parameters,
        ;; told about every local made since it last saw the context
        tc! (fn [lps]
              (let [[t tenv tlps k] @tc-state
                    [t k] (if (and t (identical? tenv @env) (= tlps lps)) [t k] [(next-tc budget @env lps) 0])]
                (register-locals! lctx t k)
                (vreset! tc-state [t @env lps (count @(:order lctx))])
                t))
        tc #(tc! lparams)
        whnf #(tc/whnf (tc) %)
        infer #(tc/infer-type (tc) %)
        def-eq? #(tc/def-eq? (tc) %1 %2)
        ensure-type #(tc/ensure-sort (tc) (infer %))
        local! (fn [nm type] (mk-local! lctx nm (consume-type-annotations type) :default))
        local-for (fn [p] (mk-local! lctx (e/binder-name p) (consume-type-annotations (e/binder-type p)) (e/binder-info p)))
        check-name! (fn [nm] (when (env/lookup @env nm)
                               (err :already-declared (str "`" nm "` is already declared") :name nm)))
        declare! (fn [ci] (check-name! (:name ci)) (vswap! env env/add-constant ci))
        param-type (fn [i] (:type (local-decl lctx (nth @params i))))
        ind-occ? (fn [x] (and (e/const? x) (contains? ind-names (e/const-name x))))
        has-ind-occ? (fn [x] (find? x ind-occ?))
        valid-ind-app? (fn [t i]
                         (let [args (e/get-app-args t)]
                           (and (expr-eq? (e/get-app-fn t) (nth ind-consts i))
                                (== (count args) (+ np (aget nindices i)))
                                (every? true? (map expr-eq? @params (subvec args 0 np)))
                                ;; occurrences in the indices are unsound in general (lean4#2125)
                                (not-any? has-ind-occ? (subvec args np)))))
        valid-ind-app (fn [t] (or (first (filter #(valid-ind-app? t %) (range ntypes))) -1))
        rec-argument (fn [t]
                       (loop [t (whnf t)]
                         (if (e/pi? t)
                           (recur (whnf (e/instantiate1 (e/binder-body t) (local-for t))))
                           (valid-ind-app t))))
        get-indices (fn [t]
                      (let [i (valid-ind-app t)]
                        (when (neg? i)
                          (err :invalid-inductive-app (str "invalid inductive application in recursor construction: " t)))
                        [i (subvec (e/get-app-args t) np)]))
        ctor-fields (fn [c with-rec?]
                      ;; [result-type fields recursive-fields] over the parameters
                      (loop [t (:type c), i 0, bu [], u []]
                        (if (e/pi? t)
                          (if (< i np)
                            (recur (e/instantiate1 (e/binder-body t) (nth @params i)) (inc i) bu u)
                            (let [x (local-for t)
                                  u (if (and with-rec? (>= (rec-argument (e/binder-type t)) 0)) (conj u x) u)]
                              (recur (e/instantiate1 (e/binder-body t) x) (inc i) (conj bu x) u)))
                          [t bu u])))
        rec-arg-target (fn [ui]
                         ;; [type-index xs indices] of a recursive field ui : xs -> I As is
                         (loop [t (whnf (infer ui)), xs []]
                           (if (e/pi? t)
                             (let [x (local-for t)] (recur (whnf (e/instantiate1 (e/binder-body t) x)) (conj xs x)))
                             (let [[i idx] (get-indices t)] [i xs idx]))))
        all-names (mapv :name types)]

    ;; check_duplicated_univ_params
    (when-let [dup (first (for [[p k] (frequencies lparams) :when (> k 1)] p))]
      (err :duplicate-level-param
           (str "failed to add declaration to environment, duplicate universe level parameter: '" dup "'")
           :param dup))

    ;; check_inductive_types
    (doseq [idx (range ntypes)]
      (let [{:keys [name type]} (nth types idx), first? (zero? idx)]
        (check-name! name)
        (check-name! (rec-name name))
        (check-no-fvar! name type)
        (tc/check (tc) type)
        (let [[type i] (loop [type (whnf type), i 0]
                         (if (e/pi? type)
                           (if (< i np)
                             (let [p (if first?
                                       (let [p (local-for type)] (vswap! params conj p) p)
                                       (do (when-not (def-eq? (e/binder-type type) (param-type i))
                                             (err :param-mismatch "parameters of all inductive datatypes must match"
                                                  :name name))
                                           (nth @params i)))]
                               (recur (whnf (e/instantiate1 (e/binder-body type) p)) (inc i)))
                             (do (aset nindices idx (inc (aget nindices idx)))
                                 (recur (whnf (e/instantiate1 (e/binder-body type) (local-for type))) i)))
                           [type i]))]
          (when-not (== i np)
            (err :num-params "number of parameters mismatch in inductive datatype declaration" :name name))
          (let [lvl (e/sort-level (tc/ensure-sort (tc) type))]
            (if first?
              (do (vreset! result-level lvl) (vreset! not-zero? (l/never-zero? lvl)))
              (when-not (l/equivalent? lvl @result-level)
                (err :universe-mismatch "mutually inductive types must live in the same universe" :name name)))))))

    ;; declare_inductive_types
    (let [rec? (boolean (some (fn [c] (loop [t (:type c)]
                                        (cond (not (e/pi? t)) false
                                              (has-ind-occ? (e/binder-type t)) true
                                              :else (recur (e/binder-body t)))))
                              (mapcat :ctors types)))
          reflexive? (boolean (some (fn [c] (loop [t (:type c)]
                                              (cond (not (e/pi? t)) false
                                                    (and (e/pi? (e/binder-type t)) (has-ind-occ? (e/binder-type t))) true
                                                    :else (recur (e/binder-body t)))))
                                    (mapcat :ctors types)))]
      (doseq [idx (range ntypes)]
        (let [t (nth types idx)]
          (declare! {:kind :induct :name (:name t) :level-params lparams :type (:type t)
                     :num-params np :num-indices (aget nindices idx) :all all-names
                     :ctors (mapv :name (:ctors t)) :num-nested nnested :rec? rec?
                     :reflexive? reflexive? :unsafe? (boolean unsafe?)}))))

    ;; check_constructors
    (doseq [idx (range ntypes)]
      (let [found (HashSet.)]
        (doseq [{cn :name ct :type} (:ctors (nth types idx))]
          (when-not (.add found cn)
            (err :duplicate-ctor (str "duplicate constructor name '" cn "'") :name cn))
          (check-name! cn)
          (check-no-fvar! cn ct)
          (tc/check (tc) ct)
          (let [t (loop [t ct, i 0]
                    (if (e/pi? t)
                      (if (< i np)
                        (do (when-not (def-eq? (e/binder-type t) (param-type i))
                              (err :param-mismatch (str "arg #" (inc i) " of '" cn "' does not match inductive datatypes parameters'")
                                   :name cn))
                            (recur (e/instantiate1 (e/binder-body t) (nth @params i)) (inc i)))
                        (let [dom (e/binder-type t)
                              s (e/sort-level (ensure-type dom))]
                          ;; a field's sort is at most the datatype's, unless the datatype is a predicate
                          (when-not (or (l/geq? @result-level s) (l/normalizes-to-zero? @result-level))
                            (err :universe-too-big
                                 (str "universe level of type_of(arg #" (inc i) ") of '" cn
                                      "' is too big for the corresponding inductive datatype")
                                 :name cn))
                          (when-not unsafe?
                            ;; check_positivity
                            (loop [ft dom]
                              (let [ft (whnf ft)]
                                (when (has-ind-occ? ft)
                                  (if (e/pi? ft)
                                    (do (when (has-ind-occ? (e/binder-type ft))
                                          (err :non-positive
                                               (str "arg #" (inc i) " of '" cn "' has a non positive occurrence of the datatypes being declared")
                                               :name cn))
                                        (recur (e/instantiate1 (e/binder-body ft) (local-for ft))))
                                    (when (neg? (valid-ind-app ft))
                                      (err :non-positive
                                           (str "arg #" (inc i) " of '" cn "' contains a non valid occurrence of the datatypes being declared")
                                           :name cn)))))))
                          (recur (e/instantiate1 (e/binder-body t) (local-for t)) (inc i))))
                      t))]
            (when-not (valid-ind-app? t idx)
              (err :invalid-ctor-type (str "invalid return type for '" cn "'") :name cn))))))

    ;; declare_constructors
    (doseq [t types]
      (doseq [[cidx c] (map-indexed vector (:ctors t))]
        (declare! {:kind :ctor :name (:name c) :level-params lparams :type (:type c) :induct (:name t)
                   :cidx cidx :num-params np :num-fields (- (pi-arity (:type c)) np) :unsafe? (boolean unsafe?)})))

    ;; init_elim_level, elim_only_at_universe_zero
    (let [elim-zero?
          (cond @not-zero? false
                (> ntypes 1) true
                :else
                (let [intros (:ctors (first types))]
                  (cond (> (count intros) 1) true
                        (empty? intros) false
                        :else
                        ;; one constructor: each field not in Prop must occur in the result
                        (let [[type to-check]
                              (loop [t (:type (first intros)), i 0, to-check []]
                                (if (e/pi? t)
                                  (let [x (local-for t)
                                        to-check (if (and (>= i np)
                                                          (not (l/normalizes-to-zero? (e/sort-level (ensure-type (e/binder-type t))))))
                                                   (conj to-check x) to-check)]
                                    (recur (e/instantiate1 (e/binder-body t) x) (inc i) to-check))
                                  [t to-check]))
                              res-args (e/get-app-args type)]
                          (boolean (some (fn [x] (not-any? #(expr-eq? % x) res-args)) to-check))))))]
      (vreset! elim-level
               (if elim-zero?
                 l/zero
                 (let [u (n/from-string "u")]
                   (l/param (loop [c u, i 1] (if (some #(= c %) lparams) (recur (n/append-after u i) (inc i)) c)))))))

    ;; init_K_target
    (vreset! k-target (and (== 1 ntypes) (l/normalizes-to-zero? @result-level)
                           (== 1 (count (:ctors (first types))))
                           (<= (pi-arity (:type (first (:ctors (first types))))) np)))

    ;; mk_rec_infos
    (doseq [didx (range ntypes)]
      (let [indices (loop [t (whnf (:type (nth types didx))), i 0, idx []]
                      (if (e/pi? t)
                        (if (< i np)
                          (recur (whnf (e/instantiate1 (e/binder-body t) (nth @params i))) (inc i) idx)
                          (let [x (local-for t)] (recur (whnf (e/instantiate1 (e/binder-body t) x)) (inc i) (conj idx x))))
                        idx))
            major (local! (n/from-string "t") (e/mk-apps (e/mk-apps (nth ind-consts didx) @params) indices))
            motive-type (mk-pi lctx indices (mk-pi lctx [major] (e/sort @elim-level)))
            motive-name (cond-> (n/from-string "motive") (> ntypes 1) (n/append-after (inc didx)))
            motive (local! motive-name motive-type)]
        (vswap! rec-infos conj {:motive motive :indices indices :major major :minors []})))
    (doseq [didx (range ntypes)]
      (let [t (nth types didx)]
        (doseq [c (:ctors t)]
          (let [[rt bu u] (ctor-fields c true)
                [it-idx it-indices] (get-indices rt)
                intro-app (e/mk-apps (e/mk-apps (e/const (:name c) levels) @params) bu)
                c-app (e/app (e/mk-apps (:motive (nth @rec-infos it-idx)) it-indices) intro-app)
                v (mapv (fn [ui]
                          (let [[ih-idx xs ih-indices] (rec-arg-target ui)
                                ih-app (e/app (e/mk-apps (:motive (nth @rec-infos ih-idx)) ih-indices) (e/mk-apps ui xs))]
                            (local! (n/append-after (:name (local-decl lctx ui)) "_ih") (mk-pi lctx xs ih-app))))
                        u)
                minor-type (mk-pi lctx bu (mk-pi lctx v c-app))
                minor (local! (n/replace-prefix (:name c) (:name t) n/anonymous) minor-type)]
            (vswap! rec-infos update-in [didx :minors] conj minor)))))

    ;; declare_recursors
    (let [infos @rec-infos
          cs (mapv :motive infos)
          minors (vec (mapcat :minors infos))
          param? (= l/PARAM (l/tag @elim-level))
          rec-levels (if param? (into [@elim-level] levels) levels)
          rec-lparams (if param? (into [(l/param-name @elim-level)] lparams) lparams)
          minor-idx (volatile! 0)]
      (doseq [didx (range ntypes)]
        (let [{:keys [motive indices major]} (nth infos didx)
              c-app (e/app (e/mk-apps motive indices) major)
              rec-ty (infer-implicit (mk-pi lctx @params (mk-pi lctx cs (mk-pi lctx minors (mk-pi lctx indices (mk-pi lctx [major] c-app))))))
              rules (mapv (fn [c]
                            (let [[_ bu u] (ctor-fields c true)
                                  v (mapv (fn [ui]
                                            (let [[it-idx xs it-indices] (rec-arg-target ui)
                                                  rec-app (-> (e/const (rec-name (:name (nth types it-idx))) rec-levels)
                                                              (e/mk-apps @params) (e/mk-apps cs) (e/mk-apps minors)
                                                              (e/mk-apps it-indices)
                                                              (e/app (e/mk-apps ui xs)))]
                                              (mk-lambda lctx xs rec-app)))
                                          u)
                                  e-app (e/mk-apps (e/mk-apps (nth minors @minor-idx) bu) v)
                                  rhs (mk-lambda lctx @params (mk-lambda lctx cs (mk-lambda lctx minors (mk-lambda lctx bu e-app))))]
                              (vswap! minor-idx inc)
                              {:ctor (:name c) :nfields (count bu) :rhs rhs}))
                          (:ctors (nth types didx)))]
          (declare! {:kind :rec :name (rec-name (:name (nth types didx))) :level-params rec-lparams :type rec-ty
                     :all all-names :num-params np :num-indices (aget nindices didx) :num-motives (count cs)
                     :num-minors (count minors) :rules rules :k? @k-target :unsafe? (boolean unsafe?)})))

      ;; check_recursors: each recursor type is well typed and each computation rule preserves types
      (doseq [didx (range ntypes)]
        (let [rn (rec-name (:name (nth types didx)))]
          (tc/check (tc! rec-lparams) (:type (env/lookup! @env rn)))
          (let [rec-pre (-> (e/const rn rec-levels) (e/mk-apps @params) (e/mk-apps cs) (e/mk-apps minors))]
            (doseq [c (:ctors (nth types didx))]
              (let [[rt bu _] (ctor-fields c false)
                    [_ it-indices] (get-indices rt)
                    intro-app (e/mk-apps (e/mk-apps (e/const (:name c) levels) @params) bu)
                    lhs (e/app (e/mk-apps rec-pre it-indices) intro-app)
                    t (tc! rec-lparams)
                    expected (tc/infer-type t lhs)
                    reduct (tc/whnf t lhs)
                    actual (tc/infer-type t reduct)]
                (when-not (tc/def-eq? t actual expected)
                  (err :rec-not-type-preserving
                       (str "generated recursor computation rule for '" (:name c) "' is not type-preserving")
                       :name (:name c)))))))))
    @env))

;; --- environment::add_inductive -------------------------------------------------------------

(defn- restore-nested
  "The nested case of environment::add_inductive: the auxiliary block's
  constants mapped back, then everything rewritten re-checked."
  [env d res aux-env budget]
  (let [types (:types d)
        ntypes (count types)
        first-name (:name (first types))
        all-names (mapv :name types)
        main (env/lookup! aux-env first-name)
        ;; mk_aux_rec_name_map: the auxiliary recursors become <first>.rec_<i>
        aux-rec-pairs (mapv (fn [i] [(rec-name (nth (:all main) i)) (n/append-after (rec-name first-name) (inc (- i ntypes)))])
                            (range ntypes (count (:all main))))
        aux-rec-names (into {} aux-rec-pairs)
        restore-rec (fn [rn]
                      (let [new-rn (get aux-rec-names rn rn)
                            rec (env/lookup! aux-env rn)]
                        (assoc rec
                               :name new-rn
                               :type (restore res (:type rec) aux-env aux-rec-names)
                               :all all-names
                               :rules (mapv (fn [rule]
                                              {:ctor (if (= new-rn rn) (:ctor rule) (restore-ctor-name res aux-env (:ctor rule)))
                                               :nfields (:nfields rule)
                                               :rhs (restore res (:rhs rule) aux-env aux-rec-names)})
                                            (:rules rec)))))
        out (volatile! env)
        new-recs (volatile! [])]
    (doseq [t types]
      (let [ind (env/lookup! aux-env (:name t))]
        (vswap! out env/add-constant (assoc ind :all all-names))
        (doseq [cn (:ctors ind)]
          (let [ctor (env/lookup! aux-env cn)]
            (vswap! out env/add-constant (assoc ctor :type (restore res (:type ctor) aux-env {})))))
        (let [rec (restore-rec (rec-name (:name t)))]
          (vswap! out env/add-constant rec)
          (vswap! new-recs conj (:name rec)))))
    (doseq [[rn _] aux-rec-pairs]
      (let [rec (restore-rec rn)]
        (vswap! out env/add-constant rec)
        (vswap! new-recs conj (:name rec))))
    ;; the parametric arguments Ds of the replaced applications I Ds appear nowhere in the
    ;; auxiliary declaration: check them here, in the final environment (lean4#14577)
    (let [t (next-tc budget @out (:lparams d))]
      (register-locals! (:params-lctx res) t 0)
      (doseq [[_ nested] (:aux2nested res)] (tc/check t nested)))
    ;; re-check everything restore_nested rewrote
    (let [t (next-tc budget @out (:lparams d))]
      (doseq [ty types, c (:ctors ty)] (tc/check t (:type (env/lookup! @out (:name c))))))
    (doseq [rn @new-recs]
      (let [rec (env/lookup! @out rn), t (next-tc budget @out (:level-params rec))]
        (tc/check t (:type rec))
        (doseq [rule (:rules rec)] (tc/check t (:rhs rule)))))
    @out))

(defn add-declaration
  "Lean's environment::add_inductive on a declaration {:lparams [names]
  :nparams k :unsafe? bool :types [{:name :type :ctors [{:name :type}]}]}:
  env with every constant of the block generated, checked and added."
  ([env d] (add-declaration env d {}))
  ([env d {:keys [fuel]}]
   (prim/check-inductive! d)
   (doseq [t (:types d)]
     (check-no-fvar! (:name t) (:type t))
     (check-no-nested-aux! (:name t) (:type t))
     (doseq [c (:ctors t)]
       (check-no-fvar! (:name c) (:type c))
       (check-no-nested-aux! (:name c) (:type c))))
   (check-uniform-ind-occs! d)
   (let [res (elim-nested env d)
         res (assoc res :aux2nested-map (into {} (:aux2nested res)))
         nnested (count (:aux2nested res))
         budget (mk-budget fuel (:unsafe? d))
         aux-env (add-core env (:decl res) nnested budget)]
     (if (zero? nnested)
       aux-env
       (restore-nested env d res aux-env budget)))))

(defn generated-constants
  "The constants add-declaration generated for d, in Lean's order: each
  type, its constructors and its recursor, then the auxiliary recursors
  <first>.rec_<i>."
  [env d]
  (let [first-rec (rec-name (:name (first (:types d))))
        naux (- (:num-motives (env/lookup! env first-rec)) (count (:types d)))]
    (concat (mapcat (fn [t] (concat [(env/lookup! env (:name t))]
                                    (map #(env/lookup! env (:name %)) (:ctors t))
                                    [(env/lookup! env (rec-name (:name t)))]))
                    (:types d))
            (map #(env/lookup! env (n/append-after first-rec %)) (range 1 (inc naux))))))

;; --- an exported group: the declaration it describes, and the comparison ---------------------

(defn- invalid-block [msg & kvs] (apply err :invalid-inductive-block (str "invalid inductive block: " msg) kvs))

(defn- level-params-of [x]
  (let [out (HashSet.), seen (IdentityHashMap.)]
    (letfn [(lv [lvl]
              (when (l/has-param? lvl)
                (case (int (l/tag lvl))
                  4 (.add out (l/param-name lvl))
                  1 (lv (l/pred lvl))
                  (2 3) (do (lv (l/lhs lvl)) (lv (l/rhs lvl)))
                  nil)))
            (go [y]
              (when (and (e/has-lparam? y) (not (.containsKey seen y)))
                (.put seen y true)
                (case (int (e/tag y))
                  1 (lv (e/sort-level y))
                  2 (run! lv (e/const-levels y))
                  (run! go (children y)))))]
      (go x))
    (set out)))

(defn- into-block
  "A record's type with its universe parameters renamed, by position, to
  the block's; it must declare as many distinct ones and mention no others."
  [row block]
  (let [lps (:level-params row)]
    (when-not (and (sequential? lps) (= (count lps) (count block)))
      (invalid-block (str "'" (:name row) "' has " (count lps) " universe parameters, the block " (count block))
                     :name (:name row)))
    (when-not (and (every? #(instance? writ.kernel.name.Name %) lps) (apply distinct? nil lps))
      (invalid-block (str "'" (:name row) "' has a duplicate or invalid universe parameter") :name (:name row)))
    (when-let [p (first (remove (set lps) (level-params-of (:type row))))]
      (invalid-block (str "'" (:name row) "' mentions the undeclared universe parameter '" p "'") :name (:name row)))
    (let [rename (into {} (keep (fn [[a b]] (when-not (= a b) [a (l/param b)]))) (map vector lps block))]
      (if (empty? rename) (:type row) (e/instantiate-lparams (:type row) rename)))))

(defn declaration-of
  "The declaration an exported group describes: the block's universe
  parameters, parameter count and safety are its first type's; each type
  lists its constructors, a bijection with the constructor records."
  [group]
  (let [types (:types group), ctors (:ctors group)]
    (when (empty? types) (invalid-block "it must contain at least one inductive type"))
    (let [ind0 (first types)
          block (:level-params ind0)
          rows (reduce (fn [m c]
                         (when-not (= :ctor (:kind c)) (invalid-block (str "'" (:name c) "' is not a constructor")))
                         (when (contains? m (:name c)) (invalid-block (str "duplicate constructor record '" (:name c) "'")))
                         (assoc m (:name c) c))
                       {} ctors)
          listed (HashSet.)
          dtypes (mapv (fn [ind]
                         (when-not (and (= :induct (:kind ind)) (sequential? (:ctors ind)))
                           (invalid-block (str "'" (:name ind) "' is not an inductive type record")))
                         {:name (:name ind)
                          :type (into-block ind block)
                          :ctors (mapv (fn [cn]
                                         (let [row (or (get rows cn)
                                                       (invalid-block (str "'" (:name ind) "' lists constructor '" cn "', which has no record")))]
                                           (when-not (.add listed cn)
                                             (invalid-block (str "constructor '" cn "' is listed twice")))
                                           {:name cn :type (into-block row block)}))
                                       (:ctors ind))})
                       types)]
      (doseq [c ctors]
        (when-not (.contains listed (:name c))
          (invalid-block (str "constructor record '" (:name c) "' is not listed by any of its inductive types"))))
      (when-not (and (int? (:num-params ind0)) (not (neg? (:num-params ind0))))
        (invalid-block "invalid number of parameters"))
      {:lparams (vec block) :nparams (:num-params ind0) :unsafe? (boolean (:unsafe? ind0)) :types dtypes})))

(defn- kind-name [ci] (case (:kind ci) :induct "inductive type" :ctor "constructor" :rec "recursor" "declaration"))

(defn- same? [g x rename]
  (and (some? x) (expr-eq? (if (empty? rename) g (e/instantiate-lparams g rename)) x)))

(defn- difference
  "The first field in which exported record x differs from generated g, or nil."
  [g x]
  (let [glps (:level-params g), xlps (:level-params x)]
    (cond
      (not= (:kind g) (:kind x)) "kind"
      (not (and (sequential? xlps) (= (count glps) (count xlps))
                (every? #(instance? writ.kernel.name.Name %) xlps) (apply distinct? nil xlps))) "level-params"
      :else
      (let [rename (into {} (keep (fn [[a b]] (when-not (= a b) [a (l/param b)]))) (map vector glps xlps))
            fields (fn [ks] (first (filter #(not= (get g %) (get x %)) ks)))]
        (cond
          (not (same? (:type g) (:type x) rename)) "type"
          :else
          (case (:kind g)
            :induct (some-> (fields [:num-params :num-indices :all :ctors :num-nested :rec? :reflexive? :unsafe?]) name)
            :ctor (some-> (fields [:induct :cidx :num-params :num-fields :unsafe?]) name)
            :rec (or (some-> (fields [:all :num-params :num-indices :num-motives :num-minors :k? :unsafe?]) name)
                     (let [gr (:rules g), xr (:rules x)]
                       (if-not (and (sequential? xr) (= (count gr) (count xr)))
                         "rules"
                         (first (keep (fn [i]
                                        (let [a (nth gr i), b (nth xr i)]
                                          (cond (not= (:ctor a) (:ctor b)) (str "rules[" i "].ctor")
                                                (not= (:nfields a) (:nfields b)) (str "rules[" i "].nfields")
                                                (not (same? (:rhs a) (:rhs b) rename)) (str "rules[" i "].rhs"))))
                                      (range (count gr)))))))
            "kind"))))))

(defn- compare-records!
  "One-to-one comparison of the exported records with the generated constants."
  [generated group]
  (let [rows (reduce (fn [m ci]
                       (when (contains? m (:name ci)) (invalid-block (str "duplicate record '" (:name ci) "'")))
                       (assoc m (:name ci) ci))
                     {} (concat (:types group) (:ctors group) (:recs group)))
        left (reduce (fn [rows g]
                       (let [x (or (get rows (:name g))
                                   (invalid-block (str "missing " (kind-name g) " '" (:name g) "'") :name (:name g)))]
                         (when-let [f (difference g x)]
                           (err :export-mismatch
                                (str "exported " (kind-name g) " '" (:name g) "' differs from the generated declaration in " f)
                                :name (:name g) :field f))
                         (dissoc rows (:name g))))
                     rows generated)]
    (when (seq left)
      (invalid-block (str "record '" (key (first left)) "' is not generated by the declaration") :name (key (first left))))))

(defn add-inductive
  "env with an exported inductive group ({:kind :inductive-group :types
  :ctors :recs}) admitted: the declaration it describes is checked and its
  constants generated, and every exported record must equal its generated
  counterpart.  The environment holds the generated constants.  A
  rejection throws ex-info with :kernel/error.  Options: :fuel."
  ([env group] (add-inductive env group {}))
  ([env group opts]
   (let [d (declaration-of group)
         out (add-declaration env d opts)]
     (compare-records! (generated-constants out d) group)
     out)))

(defn add-item
  "env with one export item admitted: an inductive group through
  add-inductive, a mutual block of definitions through
  writ.kernel.tc/add-mutual, any other declaration through
  writ.kernel.tc/add-decl."
  ([env item] (add-item env item {}))
  ([env item opts]
   (case (:kind item)
     :inductive-group (add-inductive env item opts)
     :mutual-defs (tc/add-mutual env (:decls item) opts)
     (tc/add-decl env item opts))))
