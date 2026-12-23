(ns writ.lean.tc
  "The meta layer's type inference and definitional equality, following
  Lean v4.33.1's kernel/type_checker.cpp and Meta/InferType.lean.  Not
  trusted: whatever is built with it goes back through the kernel.

  infer-type checks applications and let values as it goes.  is-def-eq
  asks the kernel's def-eq? (writ.kernel.tc, Lean's lazy delta reduction
  and caches) with the local context registered, and falls back to a
  whnf-both-sides comparison when the context has let-bindings or a term
  holds a metavariable, which the kernel does not take.

  A state is a map {:env :lctx :next-id ...}; :lctx is a
  writ.lean.reduce local context.

  Ported from Ansatz's src/ansatz/kernel/tc.clj (Apache 2.0).  See NOTICE."
  (:require [writ.kernel.level :as kl]
            [writ.kernel.name :as kn]
            [writ.kernel.tc :as ktc]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.reduce :as red]))

;; --- state -------------------------------------------------------------------------------

(def ^:dynamic *kernel-tcs-kept*
  "How many kernel checkers a state keeps (kernel-tc), the most recently used. A proof search
  makes a new local context under every binder it enters, and a checker kept for each held
  gigabytes in one check, past what its heartbeats count: ewd840-n's rank:initiate-probe made
  over 200,000 (writ-c7d.136). A checker is a few KB empty, more with its caches. A dropped
  context asked for again gets a new checker, which gives the same answers but redoes what
  the old one had cached, so a check may spend more heartbeats than with no bound:
  quint-lock-mutex-spec's quint-lock:pick spent 2.2% more at 64 and 10 heartbeats more at
  1024, its quint-lock:leave 2.9%, 2.0% and 0.75% more at 64, 1024 and 4096. At 16384 they
  spend what they did, but ewd840-n's obligations kept 9 GB."
  1024)

(defn- new-kernel-tc-cache
  "An empty cache of kernel checkers: [identity-map equal-map clock], each map from a local
  context to an entry [checker last-used], the clock counting the cache's uses."
  []
  (object-array [(java.util.IdentityHashMap.) (java.util.HashMap.) 0]))

(defn- drop-least-used!
  "Drop the least recently used half of cache's checkers. The caller holds cache's lock."
  [^objects cache]
  (let [^java.util.Map ident (aget cache 0)
        ^java.util.Map eqm (aget cache 1)
        entries (sort-by #(- (long (aget ^objects % 1))) (vals eqm))
        kept (java.util.IdentityHashMap.)]
    (doseq [en (take (quot *kernel-tcs-kept* 2) entries)] (.put kept en true))
    (doseq [^java.util.Map m [ident eqm]
            k (vec (keep (fn [[k en]] (when-not (.containsKey kept en) k)) m))]
      (.remove m k))))

(defn- new-kernel-tc
  "A kernel checker for env with lctx's locals registered."
  [st lctx]
  (let [tc (ktc/mk-tc (:env st) {:safety :unsafe})]
    (doseq [[id d] lctx]
      (when (:type d)
        (ktc/add-local! tc (long id) (:name d) (:type d))))
    tc))

(defn mk-tc-state
  "A fresh type checker state over env.  The whnf and infer caches hold
  results for terms without free variables, which depend on env alone, so
  every state over the same env (by identity) shares them."
  [env]
  {:env env
   :lctx (red/empty-lctx)
   :next-id (atom 0)
   :whnf-cache (env/memo env ::caches :whnf #(atom {}))
   :def-eq-cache (atom #{})
   :def-neq-cache (atom #{})
   ;; kernel checkers, one per local context, the most recently used (see kernel-tc)
   :kernel-tc-cache (new-kernel-tc-cache)
   ;; instance-synthesis memo (goal type -> instance or nil), Lean's synthInstance cache
   :synth-memo (atom {})
   ;; types of closed terms
   :infer-cache (env/memo env ::caches :infer #(atom {}))})

(defn- lctx-max-id [lctx]
  (reduce-kv (fn [m id _] (if (> (long id) m) (long id) m)) -1 lctx))

(defn attach-lctx
  "st with lctx attached and :next-id moved past its largest fvar id, so
  fresh binder ids never collide with the context's."
  [st lctx]
  (let [mx (lctx-max-id lctx)]
    (swap! (:next-id st) (fn [v] (if (> (inc mx) v) (inc mx) v)))
    (assoc st :lctx (red/ordered-lctx lctx))))

(defn mk-tc-state-with-locals
  "A state with lctx-map ({fvar-id {:name :type ...}}) registered as locals."
  [env lctx-map]
  (let [st (mk-tc-state env)
        lctx (reduce-kv (fn [l id {:keys [name type]}] (if type (red/lctx-add-local l id name type) l))
                        (:lctx st) lctx-map)]
    (attach-lctx st lctx)))

(defn- fresh-id! [st] (swap! (:next-id st) inc))

(declare infer-type is-def-eq is-def-eq-fallback is-def-eq* ensure-sort ensure-pi try-eta)

(defn cached-whnf [st x]
  (let [opts {:infer-fn (fn [y] (infer-type st y))
              :is-def-eq-fn (fn [a b] (is-def-eq st a b))}]
    (if (e/has-fvar-flag x)
      (red/whnf (:env st) x (:lctx st) opts)
      (or (get @(:whnf-cache st) x)
          (let [r (red/whnf (:env st) x (:lctx st) opts)]
            (swap! (:whnf-cache st) assoc x r)
            r)))))

(defn- tc-error! [msg data]
  (throw (ex-info (str "Type error: " msg) (merge {:kind :type-error} data))))

;; --- inference -------------------------------------------------------------------------------

(defn- infer-fvar-type [st x]
  (if-let [decl (red/lctx-lookup (:lctx st) (e/fvar-id x))]
    (:type decl)
    (tc-error! "Unknown free variable" {:id (e/fvar-id x)})))

(def ^:dynamic ^:private *infer-only*
  "Bound true by `infer-type-only`: applications and let values are not checked."
  false)

(defn- infer-type-core [st x]
  (case (e/tag x)
    :bvar (tc-error! "Loose bound variable in infer-type" {:expr x})
    :mvar (tc-error! "Metavariable in infer-type" {:expr x})
    :sort (e/sort' (lvl/succ (e/sort-level x)))
    :const (let [ci (env/lookup! (:env st) (e/const-name x))
                 levels (e/const-levels x)]
             (when (not= (count (:level-params ci)) (count levels))
               (tc-error! "Universe level mismatch"
                          {:name (e/const-name x) :expected (count (:level-params ci)) :actual (count levels)}))
             (e/instantiate-level-params (:type ci) (zipmap (:level-params ci) levels)))
    :app (let [fn-type (cached-whnf st (infer-type st (e/app-fn x)))
               [_ dom-type body _] (ensure-pi st fn-type)]
           (when-not *infer-only*
             (let [arg-type (infer-type st (e/app-arg x))]
               (when-not (is-def-eq st arg-type dom-type)
                 (tc-error! "Type mismatch in application"
                            {:expected dom-type :actual arg-type :fn (e/app-fn x) :arg (e/app-arg x)}))))
           (e/instantiate1 body (e/app-arg x)))
    :lam (let [dom-type (e/lam-type x)
               _ (ensure-sort st (infer-type st dom-type))
               fv-id (fresh-id! st)
               st' (update st :lctx red/lctx-add-local fv-id (e/lam-name x) dom-type)
               body-type (infer-type st' (e/instantiate1 (e/lam-body x) (e/fvar fv-id)))]
           (e/forall' (e/lam-name x) dom-type (e/abstract1 body-type fv-id) (e/lam-info x)))
    :forall (let [dom-type (e/forall-type x)
                  dom-level (e/sort-level (ensure-sort st (infer-type st dom-type)))
                  fv-id (fresh-id! st)
                  st' (update st :lctx red/lctx-add-local fv-id (e/forall-name x) dom-type)
                  cod-level (e/sort-level (ensure-sort st' (infer-type st' (e/instantiate1 (e/forall-body x) (e/fvar fv-id)))))]
              (e/sort' (lvl/imax dom-level cod-level)))
    :let (let [_ (when-not *infer-only*
                   (let [val-type (infer-type st (e/let-value x))]
                     (ensure-sort st (infer-type st (e/let-type x)))
                     (when-not (is-def-eq st val-type (e/let-type x))
                       (tc-error! "Let value type mismatch" {:expected (e/let-type x) :actual val-type}))))
               fv-id (fresh-id! st)
               st' (update st :lctx red/lctx-add-let fv-id (e/let-name x) (e/let-type x) (e/let-value x))
               body-type (infer-type st' (e/instantiate1 (e/let-body x) (e/fvar fv-id)))]
           (e/instantiate1 (e/abstract1 body-type fv-id) (e/let-value x)))
    :lit-nat (e/const' kn/nat [])
    :lit-str (e/const' kn/string-name [])
    ;; metadata is type-transparent (Lean's infer_type_core)
    :mdata (infer-type st (loop [b (e/mdata-expr x)] (if (e/mdata? b) (recur (e/mdata-expr b)) b)))
    :proj (let [struct-type (cached-whnf st (infer-type st (e/proj-struct x)))
                [head args] (e/get-app-fn-args struct-type)]
            (when-not (e/const? head)
              (tc-error! "Projection target not an inductive" {:type struct-type :proj x}))
            (let [ind-ci (env/lookup! (:env st) (e/const-name head))]
              (when-not (env/induct? ind-ci)
                (tc-error! "Projection target not an inductive" {:type struct-type}))
              (when (not= 1 (count (:ctors ind-ci)))
                (tc-error! "Projection on non-structure inductive" {:name (e/const-name head)}))
              (let [ctor-ci (env/lookup! (:env st) (first (:ctors ind-ci)))
                    ctor-type (e/instantiate-level-params (:type ctor-ci)
                                                          (zipmap (:level-params ctor-ci) (e/const-levels head)))
                    num-params (:num-params ctor-ci)
                    params (subvec (vec args) 0 (min num-params (count args)))
                    peeled (loop [t ctor-type ps params]
                             (if (and (seq ps) (e/forall? t))
                               (recur (e/instantiate1 (e/forall-body t) (first ps)) (rest ps))
                               t))
                    field-idx (e/proj-idx x)]
                (loop [t peeled i 0]
                  (if (and (e/forall? t) (< i field-idx))
                    (recur (e/instantiate1 (e/forall-body t) (e/proj (e/proj-type-name x) i (e/proj-struct x))) (inc i))
                    (if (e/forall? t)
                      (e/forall-type t)
                      (tc-error! "Not enough fields in constructor" {:idx field-idx :type t})))))))))

(defn infer-type
  "x's type in st, checking applications and let values on the way.  Types
  of closed terms are cached per state."
  [st x]
  (cond
    (e/fvar? x) (infer-fvar-type st x)
    (or (e/has-fvar-flag x) (e/has-mvar? x)) (infer-type-core st x)
    :else (or (get @(:infer-cache st) x)
              (let [t (infer-type-core st x)]
                ;; a type inferred without the checks is not cached for checking inference
                (when-not *infer-only* (swap! (:infer-cache st) assoc x t))
                t))))

(defn infer-type-only
  "x's type in st without checking it: Lean's Meta `inferType`, which instantiates a function's
  type with its arguments and compares none of them with their domains. Checking inference
  re-checks every subterm of x, and a term under a binder (its free variables) is never cached,
  so simp inferring the type of a proof it is composing, or a discrimination tree the type of
  each argument it keys, did work quadratic in the term (writ-c7d.90). What is built from it is
  checked by the kernel."
  [st x]
  (binding [*infer-only* true] (infer-type st x)))

(defn ensure-sort
  "x's whnf, which must be a sort."
  [st x]
  (let [x' (cached-whnf st x)]
    (if (e/sort? x') x' (tc-error! "Expected a sort (Type/Prop)" {:got x'}))))

(defn ensure-pi
  "x's whnf, which must be a Pi: [name domain body info]."
  [st x]
  (let [x' (cached-whnf st x)]
    (if (e/forall? x')
      [(e/forall-name x') (e/forall-type x') (e/forall-body x') (e/forall-info x')]
      (tc-error! "Expected a function type (Pi/forall)" {:got x'}))))

;; --- definitional equality ------------------------------------------------------------------

(defn- is-sort-zero? [st x]
  (let [t (cached-whnf st x)] (and (e/sort? t) (lvl/level-zero? (e/sort-level t)))))

(defn- is-prop? [st x] (is-sort-zero? st (infer-type st x)))

(defn- proof-irrelevant?
  "Are t and s proofs of the same proposition?"
  [st t s]
  (try
    (let [tt (infer-type st t)]
      (when (is-prop? st tt)
        (is-def-eq st tt (infer-type st s))))
    (catch Exception _ false)))

(defn kernel-tc
  "The kernel checker (writ.kernel.tc) for st's environment and local
  context, cached on st per context (kernel-tc-cache); nil when the context
  has let-bindings, which the kernel's local registration does not take."
  [st]
  (let [lctx (:lctx st)
        ^objects cache (:kernel-tc-cache st)
        locals? #(every? (fn [[_ d]] (= :local (:tag d))) lctx)]
    (if-not cache
      (when (locals?) (new-kernel-tc st lctx))
      (or (locking cache
            ;; an identical context first (the common case, without hashing it), then an equal one
            (let [^java.util.Map ident (aget cache 0)
                  ^java.util.Map eqm (aget cache 1)
                  clock (long (aget cache 2))]
              (when-let [^objects hit (or (.get ident lctx)
                                          (when-let [h (.get eqm lctx)] (.put ident lctx h) h))]
                (aset hit 1 clock)
                (aset cache 2 (inc clock))
                (aget hit 0))))
          (when (locals?)
            (let [tc (new-kernel-tc st lctx)]
              (locking cache
                (let [^java.util.Map ident (aget cache 0)
                      ^java.util.Map eqm (aget cache 1)
                      clock (long (aget cache 2))
                      entry (object-array [tc clock])]
                  (when (>= (.size eqm) *kernel-tcs-kept*) (drop-least-used! cache))
                  (aset cache 2 (inc clock))
                  (.put ident lctx entry)
                  (.put eqm lctx entry)))
              tc))))))

(defn is-def-eq
  "Are t and s definitionally equal in st?  The kernel's def-eq? when the
  context and terms allow it, else the comparison below."
  [st t s]
  (if-let [ktc (when-not (or (e/has-mvar? t) (e/has-mvar? s)) (kernel-tc st))]
    (try (ktc/def-eq? ktc t s)
         (catch Exception _ (is-def-eq-fallback st t s)))
    (is-def-eq-fallback st t s)))

(defn- is-def-eq-fallback [st t s]
  (or (identical? t s)
      (= t s)
      (contains? @(:def-eq-cache st) [t s])
      (contains? @(:def-eq-cache st) [s t])
      (when-not (or (contains? @(:def-neq-cache st) [t s]) (contains? @(:def-neq-cache st) [s t]))
        (let [result (boolean (is-def-eq* st t s))]
          (swap! (if result (:def-eq-cache st) (:def-neq-cache st)) conj [t s])
          result))))

(defn- under-binder [st ty]
  (let [fv-id (fresh-id! st)]
    [(e/fvar fv-id) (update st :lctx red/lctx-add-local fv-id nil ty)]))

(defn- is-def-eq* [st t s]
  (let [t' (cached-whnf st t)
        s' (cached-whnf st s)]
    (or
     (= t' s')
     (and (= (e/tag t') (e/tag s'))
          (case (e/tag t')
            ;; levels by is_equivalent, as the kernel
            :sort (kl/equivalent? (e/sort-level t') (e/sort-level s'))
            :const (and (= (e/const-name t') (e/const-name s'))
                        (= (count (e/const-levels t')) (count (e/const-levels s')))
                        (every? true? (map kl/equivalent? (e/const-levels t') (e/const-levels s'))))
            :app (and (is-def-eq st (e/app-fn t') (e/app-fn s'))
                      (is-def-eq st (e/app-arg t') (e/app-arg s')))
            :lam (let [[fv st'] (under-binder st (e/lam-type t'))]
                   (and (is-def-eq st (e/lam-type t') (e/lam-type s'))
                        (is-def-eq st' (e/instantiate1 (e/lam-body t') fv) (e/instantiate1 (e/lam-body s') fv))))
            :forall (let [[fv st'] (under-binder st (e/forall-type t'))]
                      (and (is-def-eq st (e/forall-type t') (e/forall-type s'))
                           (is-def-eq st' (e/instantiate1 (e/forall-body t') fv)
                                      (e/instantiate1 (e/forall-body s') fv))))
            :proj (and (= (e/proj-type-name t') (e/proj-type-name s'))
                       (= (e/proj-idx t') (e/proj-idx s'))
                       (is-def-eq st (e/proj-struct t') (e/proj-struct s')))
            :fvar (= (e/fvar-id t') (e/fvar-id s'))
            (:lit-nat :lit-str :bvar) (= t' s')
            false))
     (try-eta st t' s')
     (try-eta st s' t')
     (proof-irrelevant? st t' s'))))

(defn- try-eta [st t s]
  (if (and (e/lam? s) (not (e/lam? t)))
    (let [[fv st'] (under-binder st (e/lam-type s))]
      (is-def-eq st' (e/app (e/lift t 1 0) fv) (e/instantiate1 (e/lam-body s) fv)))
    false))
