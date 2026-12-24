(ns writ.kernel.tc
  "Type inference, definitional equality and declaration checking, as
  Lean's kernel does them (type_checker.cpp, environment.cpp, quot.cpp).

  A checker is a map (mk-tc) holding the environment, a local context of
  free variables (id -> {:name :type :value :info}), an optional fuel
  budget, and the caches Lean keeps per checker: whnf_core, whnf,
  unfolded constants, inference (checking and infer-only), and the
  definitional-equality success and failure pair caches.  Free variable
  ids the checker makes for itself start at fresh-base, so a caller's
  small ids never meet them.

  Public API, used by the inductive checker: mk-tc, infer-type (infer
  only), check (infer with full checking), whnf, whnf-core, def-eq?,
  ensure-sort, ensure-pi, prop?, fresh-fvar-id!, add-local!,
  remove-local!.  add-decl admits :axiom :def :thm :opaque :quot, and
  add-mutual a mutual block of unsafe or partial definitions;
  inductive groups go through writ.kernel.inductive/add-inductive.

  Ported from Ansatz's kernel (src-java/ansatz/kernel/TypeChecker.java,
  Apache 2.0), itself a reimplementation of Lean 4's kernel (Apache 2.0,
  Microsoft Corporation).  See NOTICE."
  (:require [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.primitive :as prim]
            [writ.kernel.budget :as b]
            [writ.kernel.reduce :as r :refer [kernel-error expr-eq?]])
  (:import [java.util HashMap HashSet]))

(set! *warn-on-reflection* true)

(def fresh-base
  "Ids from here on are the checker's own locals; a caller takes one from
  fresh-fvar-id! (Ansatz's KERNEL_FRESH_BASE)."
  4611686018427387904)

(declare infer-only def-eq? prop?)

(defn mk-tc
  "A fresh checker over env.  Options:
    :fuel       a step budget (nil, the default, is unlimited)
    :fuel-cell  a volatile to share a budget with another checker
    :safety     :safe (default) :unsafe or :partial, what constants may be used
    :lparams    the universe parameters a checked term may mention (nil: any)"
  ([env] (mk-tc env {}))
  ([env {:keys [fuel fuel-cell safety lparams]}]
   {:env env
    :lctx (volatile! {})
    :next-id (volatile! fresh-base)
    :handed-out (HashSet.)
    :public-types (HashMap.)
    :fuel (or fuel-cell (volatile! fuel))
    :whnf-core-cache (r/em-new)
    :whnf-cache (r/em-new)
    :unfold-cache (r/em-new)
    :rec-rhs-cache (HashMap.)
    :infer-cache (r/em-new)
    :infer-only-cache (r/em-new)
    :success (r/ps-new)
    :shared (e/table-new)
    :stored (volatile! 0)
    :failure (r/ps-new)
    :eager (volatile! false)
    :safety (or safety :safe)
    :lparams (when lparams (set lparams))
    :infer-fn #'infer-only
    :def-eq-fn #'def-eq?
    :prop-fn #'prop?}))

(defn whnf [tc x] (r/whnf tc x))
(defn whnf-core [tc x] (r/whnf-core tc x))

;; --- local context -------------------------------------------------------------------

(defn- fresh-id! [tc] (let [v (:next-id tc), id @v] (vreset! v (inc id)) id))

(defn fresh-fvar-id!
  "A fresh free-variable id for a caller to register with add-local!."
  [tc]
  (let [id (fresh-id! tc)] (.add ^HashSet (:handed-out tc) id) id))

(defn add-local!
  "Register the free variable id with name and type.  Free variables keep
  a fixed type for the caches' sake: an id registered again must have the
  same type.  Ids from fresh-base on must come from fresh-fvar-id!."
  ([tc id nm type] (add-local! tc id nm type :default))
  ([tc id nm type info]
   (when (or (neg? id) (and (>= id fresh-base) (not (.contains ^HashSet (:handed-out tc) id))))
     (throw (kernel-error :invalid-local (str "invalid local id " id " (take one from fresh-fvar-id!)") {:id id})))
   (let [^HashMap pt (:public-types tc), prev (.get pt id)]
     (if (nil? prev)
       (.put pt id type)
       (when-not (expr-eq? prev type)
         (throw (kernel-error :invalid-local (str "local " id " is already registered with a different type")
                              {:id id})))))
   (vswap! (:lctx tc) assoc id {:name nm :type type :info info})
   (e/fvar id)))

(defn remove-local! [tc id] (vswap! (:lctx tc) dissoc id) nil)

(defn- push-local! [tc nm type info]
  (let [id (fresh-id! tc)] (vswap! (:lctx tc) assoc id {:name nm :type type :info info}) id))

(defn- push-let! [tc nm type value]
  (let [id (fresh-id! tc)] (vswap! (:lctx tc) assoc id {:name nm :type type :value value}) id))

(defn- pop-locals! [tc ids] (vswap! (:lctx tc) #(apply dissoc % ids)))

(defn- mk-binding
  "Lean's local_ctx::mk_binding: Pi (or let) binders for ids around body;
  with remove-dead-let? an unused let is dropped."
  [tc ids body remove-dead-let?]
  (let [lctx @(:lctx tc)]
    (loop [i (dec (count ids)), r (e/abstract-fvars body ids)]
      (if (neg? i)
        r
        (let [{:keys [name type value info]} (get lctx (nth ids i))
              pre (subvec ids 0 i)]
          (recur (dec i)
                 (if (some? value)
                   (if (or (not remove-dead-let?) (e/has-loose-bvar? r 0))
                     (e/let-expr name (e/abstract-fvars type pre) (e/abstract-fvars value pre) r)
                     (e/lower-loose-bvars r 1 1))
                   (e/pi name (e/abstract-fvars type pre) r (or info :default)))))))))

;; --- levels and constants ------------------------------------------------------------

(defn- undefined-param [allowed lv]
  (case (int (l/tag lv))
    0 nil
    1 (undefined-param allowed (l/pred lv))
    (2 3) (or (undefined-param allowed (l/lhs lv)) (undefined-param allowed (l/rhs lv)))
    4 (when-not (contains? allowed (l/param-name lv)) (l/param-name lv))))

(defn- check-level! [tc lv]
  (when-let [allowed (:lparams tc)]
    (when-let [p (undefined-param allowed lv)]
      (throw (kernel-error :undefined-level-param
                           (str "invalid reference to undefined universe level parameter `" p "`")
                           {:param p})))))

(defn- unsafe-decl? [ci]
  (case (:kind ci)
    :def (= :unsafe (:safety ci))
    (:thm :quot) false
    (boolean (:unsafe? ci))))

(defn- eager-reduce? [x]
  (and (e/app? x) (== 2 (e/get-app-num-args x))
       (let [f (e/get-app-fn x)] (and (e/const? f) (= n/eager-reduce (e/const-name f))))))

;; --- ensure-sort / ensure-pi / prop? -------------------------------------------------

(defn ensure-sort
  "x's whnf, which must be a sort."
  [tc x]
  (if (e/sort? x)
    x
    (let [w (whnf tc x)]
      (if (e/sort? w) w (throw (kernel-error :not-a-sort (str "type expected, got " x) {:expr x}))))))

(defn ensure-pi
  "x, or its whnf, which must be a Pi."
  [tc x]
  (if (e/pi? x)
    x
    (let [w (whnf tc x)]
      (if (e/pi? w) w (throw (kernel-error :not-a-function (str "function expected, got " x) {:expr x}))))))

;; --- inference -------------------------------------------------------------------------

(declare infer*)

(defn prop?
  "Is x a proposition: does its type whnf to Prop?  A type that is no sort
  is an error (lean4#14807)."
  [tc x]
  (let [t (whnf tc (infer* tc x true))]
    (when-not (e/sort? t)
      (throw (kernel-error :not-a-sort (str "type expected, got " t) {:expr t})))
    (l/normalizes-to-zero? (e/sort-level t))))

(defn- invalid-proj [x]
  (kernel-error :invalid-proj (str "invalid projection " (e/proj-struct-name x) "." (e/proj-idx x)) {:expr x}))

(defn- infer-proj
  "Lean's infer_proj."
  [tc x infer-only?]
  (let [type (whnf tc (infer* tc (e/proj-struct x) infer-only?))
        _ (when-not (<= 0 (e/proj-idx x) 0xFFFFFFFF) (throw (invalid-proj x)))
        I (e/get-app-fn type), args (e/get-app-args type)
        sname (e/proj-struct-name x)
        _ (when-not (and (e/const? I) (= sname (e/const-name I))) (throw (invalid-proj x)))
        ind (env/lookup! (:env tc) (e/const-name I))
        _ (when-not (and (= :induct (:kind ind)) (= 1 (count (:ctors ind)))
                         (= (count args) (+ (:num-params ind) (:num-indices ind))))
            (throw (invalid-proj x)))
        ctor (env/lookup! (:env tc) (first (:ctors ind)))
        rt (e/instantiate-lparams (:type ctor) (r/level-subst (:level-params ctor) (e/const-levels I)))
        rt (reduce (fn [rt i]
                     (let [rt (whnf tc rt)]
                       (when-not (e/pi? rt) (throw (invalid-proj x)))
                       (e/instantiate1 (e/binder-body rt) (nth args i))))
                   rt (range (:num-params ind)))
        prop-type? (prop? tc type)
        rt (reduce (fn [rt i]
                     (let [rt (whnf tc rt)]
                       (when-not (e/pi? rt) (throw (invalid-proj x)))
                       (if (pos? (e/loose-range (e/binder-body rt)))
                         (do (when (and prop-type? (not (prop? tc (e/binder-type rt)))) (throw (invalid-proj x)))
                             (e/instantiate1 (e/binder-body rt) (e/proj sname i (e/proj-struct x))))
                         (e/binder-body rt))))
                   rt (range (e/proj-idx x)))
        rt (whnf tc rt)]
    (when-not (e/pi? rt) (throw (invalid-proj x)))
    (let [res (e/binder-type rt)]
      (when (and prop-type? (not (prop? tc res))) (throw (invalid-proj x)))
      res)))

(defn- infer-const [tc x infer-only?]
  (let [nm (e/const-name x)
        ci (env/lookup! (:env tc) nm)
        lvls (e/const-levels x)]
    (when-not (= (count (:level-params ci)) (count lvls))
      (throw (kernel-error :universe-arity
                           (str "`" nm "` expects " (count (:level-params ci)) " universe arguments, got " (count lvls))
                           {:name nm :expected (count (:level-params ci)) :actual (count lvls)})))
    (when-not infer-only?
      (when (and (unsafe-decl? ci) (not= :unsafe (:safety tc)))
        (throw (kernel-error :unsafe-reference (str "invalid declaration, it uses unsafe declaration `" nm "`")
                             {:name nm})))
      (when (and (= :def (:kind ci)) (= :partial (:safety ci)) (= :safe (:safety tc)))
        (throw (kernel-error :partial-reference
                             (str "invalid declaration, safe declaration must not contain partial declaration `" nm "`")
                             {:name nm})))
      (run! #(check-level! tc %) lvls))
    (if (empty? lvls)
      (:type ci)
      (e/instantiate-lparams (:type ci) (r/level-subst (:level-params ci) lvls)))))

(defn- infer-app [tc x infer-only?]
  (if-not infer-only?
    (let [f-type (ensure-pi tc (infer* tc (e/app-fn x) false))
          arg (e/app-arg x)
          arg-type (infer* tc arg false)
          dom (e/binder-type f-type)
          eager (:eager tc)
          prev @eager]
      (when (eager-reduce? arg) (vreset! eager true))
      (try
        (when-not (def-eq? tc arg-type dom)
          (let [h (e/get-app-fn x)]
            (throw (kernel-error :app-type-mismatch
                                 (str "application type mismatch in " (if (e/const? h) (e/const-name h) h)
                                      "\n  argument type: " (whnf tc arg-type)
                                      "\n  expected:      " (whnf tc dom))
                                 {:expr x :arg-type arg-type :expected dom}))))
        (finally (vreset! eager prev)))
      (e/instantiate1 (e/binder-body f-type) arg))
    (let [f (e/get-app-fn x), args (e/get-app-args x), nargs (count args)]
      (loop [ft (infer* tc f true), i 0, j 0]
        (if (< i nargs)
          (if (e/pi? ft)
            (recur (e/binder-body ft) (inc i) j)
            (let [ft (whnf tc (e/instantiate-rev ft (subvec args j i)))]
              (when-not (e/pi? ft)
                (throw (kernel-error :not-a-function (str "function expected in " x) {:expr x})))
              (recur (e/binder-body ft) (inc i) i)))
          (e/instantiate-rev ft (subvec args j nargs)))))))

(defn- infer-lambda [tc x infer-only?]
  (let [ids (volatile! [])]
    (try
      (loop [cur x, fvs []]
        (if (e/lam? cur)
          (let [d (e/instantiate-rev (e/binder-type cur) fvs)]
            (when-not infer-only? (ensure-sort tc (infer* tc d false)))
            (let [id (push-local! tc (e/binder-name cur) d (e/binder-info cur))]
              (vswap! ids conj id)
              (recur (e/binder-body cur) (conj fvs (e/fvar id)))))
          (let [body-t (infer* tc (e/instantiate-rev cur fvs) infer-only?)]
            (mk-binding tc @ids (e/cheap-beta-reduce body-t) false))))
      (finally (pop-locals! tc @ids)))))

(defn- infer-pi [tc x infer-only?]
  (let [ids (volatile! [])]
    (try
      (loop [cur x, us [], fvs []]
        (if (e/pi? cur)
          (let [d (e/instantiate-rev (e/binder-type cur) fvs)
                s (ensure-sort tc (infer* tc d infer-only?))
                id (push-local! tc (e/binder-name cur) d (e/binder-info cur))]
            (vswap! ids conj id)
            (recur (e/binder-body cur) (conj us (e/sort-level s)) (conj fvs (e/fvar id))))
          (let [s (ensure-sort tc (infer* tc (e/instantiate-rev cur fvs) infer-only?))]
            (e/sort (reduce (fn [acc u] (l/imax u acc)) (e/sort-level s) (rseq us))))))
      (finally (pop-locals! tc @ids)))))

(defn- infer-let [tc x infer-only?]
  (let [ids (volatile! [])]
    (try
      (loop [cur x, fvs []]
        (if (e/let? cur)
          (let [type (e/instantiate-rev (e/let-type cur) fvs)
                val (e/instantiate-rev (e/let-value cur) fvs)]
            (when-not infer-only?
              (ensure-sort tc (infer* tc type false))
              (when-not (def-eq? tc (infer* tc val false) type)
                (throw (kernel-error :let-type-mismatch (str "let value type mismatch for `" (e/binder-name cur) "`")
                                     {:expr x}))))
            (let [id (push-let! tc (e/binder-name cur) type val)]
              (vswap! ids conj id)
              (recur (e/let-body cur) (conj fvs (e/fvar id)))))
          (let [body-t (infer* tc (e/instantiate-rev cur fvs) infer-only?)]
            (mk-binding tc @ids (e/cheap-beta-reduce body-t) true))))
      (finally (pop-locals! tc @ids)))))

(defn- infer* [tc x infer-only?]
  (b/check-system!)
  (when (pos? (e/loose-range x))
    (throw (kernel-error :loose-bvar "the type checker does not take terms with loose bound variables" {:expr x})))
  (let [cache (if infer-only? (:infer-only-cache tc) (:infer-cache tc))]
    (or (r/em-get cache (r/known tc x))
        (let [res (case (int (e/tag x))
                    1 (do (when-not infer-only? (check-level! tc (e/sort-level x)))
                          (e/sort (l/succ (e/sort-level x))))
                    2 (infer-const tc x infer-only?)
                    3 (infer-app tc x infer-only?)
                    4 (infer-lambda tc x infer-only?)
                    5 (infer-pi tc x infer-only?)
                    6 (infer-let tc x infer-only?)
                    7 (do (r/check-nat-size! (e/lit-value x)) (e/const n/nat []))
                    8 (e/const n/string-name [])
                    9 (infer* tc (e/mdata-expr x) infer-only?)
                    10 (infer-proj tc x infer-only?)
                    11 (if-let [d (r/lctx-decl tc (e/fvar-id x))]
                         (:type d)
                         (throw (kernel-error :unknown-fvar (str "unknown free variable " x) {:expr x}))))]
          (let [res (r/share tc res)]
            (r/em-put! cache (r/share tc x) res)
            res)))))

(defn infer-only
  "x's type without checking it (Lean's infer_type): x is assumed well formed."
  [tc x]
  (infer* tc x true))

(defn infer-type
  "x's type, inferred without checking (Lean's infer_type).  Never use it to
  admit a term: use check."
  [tc x]
  (infer* tc x true))

(defn check
  "x's type, with x fully checked (Lean's check)."
  [tc x]
  (infer* tc x false))

;; --- definitional equality: caches -----------------------------------------------------

(defn- in-pair-set? [s a b]
  (let [ha (e/hash-of a), hb (e/hash-of b)]
    (cond (< ha hb) (r/ps-contains? s a b)
          (> ha hb) (r/ps-contains? s b a)
          :else (or (r/ps-contains? s a b) (r/ps-contains? s b a)))))

(defn- add-pair! [tc s a b]
  (let [a (r/share tc a), b (r/share tc b)]
    (if (<= (e/hash-of a) (e/hash-of b)) (r/ps-add! s a b) (r/ps-add! s b a))))

(defn- succeeded-before? [tc a b] (in-pair-set? (:success tc) (r/known tc a) (r/known tc b)))
(defn- failed-before? [tc a b] (in-pair-set? (:failure tc) (r/known tc a) (r/known tc b)))
(defn- cache-success! [tc a b] (add-pair! tc (:success tc) a b))
(defn- cache-failure! [tc a b] (add-pair! tc (:failure tc) a b))

;; --- definitional equality ---------------------------------------------------------------

(declare def-eq-core)

(defn- levels-eq? [as bs]
  (and (= (count as) (count bs)) (every? true? (map l/equivalent? as bs))))

(def ^:private dont-care (e/const (n/from-string "dontcare") []))

(defn- def-eq-binding?
  "Lean's is_def_eq_binding: a chain of same-kind binders; a local only
  when a body uses it."
  [tc t s]
  (let [k (e/tag t), added (volatile! [])]
    (try
      (loop [t t, s s, subst []]
        (let [s-dom (when-not (expr-eq? (e/binder-type t) (e/binder-type s))
                      (e/instantiate-rev (e/binder-type s) subst))]
          (if (and s-dom (not (def-eq? tc (e/instantiate-rev (e/binder-type t) subst) s-dom)))
            false
            (let [subst (if (or (pos? (e/loose-range (e/binder-body t))) (pos? (e/loose-range (e/binder-body s))))
                          (let [d (or s-dom (e/instantiate-rev (e/binder-type s) subst))
                                id (push-local! tc (e/binder-name s) d (e/binder-info s))]
                            (vswap! added conj id)
                            (conj subst (e/fvar id)))
                          (conj subst dont-care))
                  t (e/binder-body t), s (e/binder-body s)]
              (if (and (== k (e/tag t)) (== k (e/tag s)))
                (recur t s subst)
                (def-eq? tc (e/instantiate-rev t subst) (e/instantiate-rev s subst)))))))
      (finally (pop-locals! tc @added)))))

(defn- quick-def-eq
  "Lean's quick_is_def_eq: 1 equal, -1 different, 0 not an easy case."
  [tc t s]
  (if (or (identical? t s) (succeeded-before? tc t s) (expr-eq? t s))
    1
    (let [tl (or (e/nat-lit? t) (e/str-lit? t)), sl (or (e/nat-lit? s) (e/str-lit? s))]
      (cond
        (and tl sl) (if (and (== (e/tag t) (e/tag s)) (= (e/lit-value t) (e/lit-value s))) 1 -1)
        (not= (e/tag t) (e/tag s)) 0
        :else (case (int (e/tag t))
                (4 5) (if (def-eq-binding? tc t s) 1 -1)
                1 (if (l/equivalent? (e/sort-level t) (e/sort-level s)) 1 -1)
                9 (if (def-eq? tc (e/mdata-expr t) (e/mdata-expr s)) 1 -1)
                0)))))

(defn- def-eq-proof-irrel [tc t s]
  (let [tt (infer-only tc t)]
    (if-not (prop? tc tt)
      0
      (if (def-eq? tc tt (infer-only tc s)) 1 -1))))

(defn- nat-zero? [x] (or (r/const0? x n/nat-zero) (and (e/nat-lit? x) (zero? (e/lit-value x)))))

(defn- nat-succ-of [x]
  (cond (e/nat-lit? x) (when (pos? (e/lit-value x)) (e/nat-lit (dec (e/lit-value x))))
        (and (e/app? x) (r/const0? (e/app-fn x) n/nat-succ)) (e/app-arg x)
        :else nil))

(defn- compare-hints
  "Lean's compare on hints: < 0 unfold t, > 0 unfold s, 0 both."
  ^long [^long t ^long s]
  (cond (and (== t -1) (== s -1)) 0
        (== t -1) 1
        (== s -1) -1
        (and (== t -2) (>= s 0)) -1
        (and (== s -2) (>= t 0)) 1
        (and (== t -2) (== s -2)) 0
        :else (compare s t)))

(defn- def-eq-args?
  "Lean's is_def_eq_args, the arguments compared first to last where Lean goes last to
  first: every pair must be equal either way, so only the cost differs. Over a model's
  `Option.bind m k` against a bind of another `m`, the m's differ at once, while the
  continuations k, misaligned, are compared all the way down, and at each level again
  after the unfolding the failure leads to: exponential in the depth (writ-c7d.160)."
  [tc t s]
  (let [ta (e/get-app-args t), sa (e/get-app-args s), k (count ta)]
    (and (== k (count sa))
         (loop [i 0]
           (or (== i k)
               (and (def-eq? tc (nth ta i) (nth sa i)) (recur (inc i))))))))

(defn- unfold-whnf-core [tc x]
  (r/check-fuel! tc)
  (r/whnf-core tc (r/unfold-definition tc x) false true))

(defn- try-unfold-proj-app [tc x]
  (when (e/proj? (e/get-app-fn x))
    (let [y (r/whnf-core tc x)]
      (when-not (expr-eq? y x)
        (r/check-fuel! tc)
        y))))

(defn- lazy-delta-step
  "Lean's lazy_delta_reduction_step: [status t s], status 1 -1 0 or :continue."
  [tc t s]
  (let [dt (r/delta-info tc t), ds (r/delta-info tc s)
        finish (fn [t s] (let [q (quick-def-eq tc t s)] [(if (zero? q) :continue q) t s]))]
    (cond
      (and (nil? dt) (nil? ds)) [0 t s]
      (nil? ds) (if-let [s2 (try-unfold-proj-app tc s)] (finish t s2) (finish (unfold-whnf-core tc t) s))
      (nil? dt) (if-let [t2 (try-unfold-proj-app tc t)] (finish t2 s) (finish t (unfold-whnf-core tc s)))
      :else
      (let [c (compare-hints (r/hints-code dt) (r/hints-code ds))]
        (cond
          (neg? c) (finish (unfold-whnf-core tc t) s)
          (pos? c) (finish t (unfold-whnf-core tc s))
          (and (e/app? t) (e/app? s) (= (:name dt) (:name ds)) (>= (r/hints-code dt) 0)
               (not (failed-before? tc t s))
               (or (and (levels-eq? (e/const-levels (e/get-app-fn t)) (e/const-levels (e/get-app-fn s)))
                        (def-eq-args? tc t s))
                   (do (cache-failure! tc t s) false)))
          [1 t s]
          :else (finish (unfold-whnf-core tc t) (unfold-whnf-core tc s)))))))

(defn- lazy-delta
  "Lean's lazy_delta_reduction: [status t s], status 1 -1 0 or :tail (the
  answer is that of the new pair)."
  [tc t s]
  (loop [t t, s s]
    (cond
      (and (nat-zero? t) (nat-zero? s)) [1 t s]
      :else
      (let [pt (nat-succ-of t), ps (nat-succ-of s)]
        (if (and pt ps)
          [:tail pt ps]
          (let [nat-red? (or (and (not (e/has-fvar? t)) (not (e/has-fvar? s))) @(:eager tc))
                tv (when nat-red? (r/reduce-nat tc t))
                sv (when (and nat-red? (nil? tv)) (r/reduce-nat tc s))]
            (cond
              tv [:tail tv s]
              sv [:tail t sv]
              :else (let [[st t s :as res] (lazy-delta-step tc t s)]
                      (if (= :continue st) (recur t s) res)))))))))

(defn- lazy-delta-proj [tc t s sname idx]
  (loop [t t, s s]
    (let [[st t s] (lazy-delta-step tc t s)]
      (cond
        (= 1 st) true
        (= :continue st) (recur t s)
        :else (let [t2 (r/reduce-proj-core tc t sname idx)
                    s2 (when t2 (r/reduce-proj-core tc s sname idx))]
                (if (and t2 s2) (def-eq-core tc t2 s2) (def-eq-core tc t s)))))))

(defn- def-eq-app? [tc t s]
  (and (e/app? t) (e/app? s)
       (let [ta (e/get-app-args t), sa (e/get-app-args s)]
         (and (def-eq? tc (e/get-app-fn t) (e/get-app-fn s))
              (= (count ta) (count sa))
              (every? true? (map #(def-eq? tc %1 %2) ta sa))))))

(defn- eta-core? [tc t s]
  (and (e/lam? t) (not (e/lam? s))
       (let [st (whnf tc (infer-only tc s))]
         (and (e/pi? st)
              (def-eq? tc t (e/lam (e/binder-name st) (e/binder-type st)
                                   (e/app (e/lift s 1) (e/bvar 0)) (e/binder-info st)))))))

(defn- eta-struct-core? [tc t s]
  (let [f (e/get-app-fn s)]
    (and (e/const? f)
         (let [ctor (env/lookup! (:env tc) (e/const-name f))]
           (and (= :ctor (:kind ctor))
                (let [args (e/get-app-args s), np (:num-params ctor)]
                  (and (= (count args) (+ np (:num-fields ctor)))
                       (r/non-rec-structure? (:env tc) (:induct ctor))
                       (def-eq? tc (infer-only tc t) (infer-only tc s))
                       (every? (fn [i] (def-eq? tc (e/proj (:induct ctor) (- i np) t) (nth args i)))
                               (range np (count args))))))))))

(defn- string-lit-core [tc t s]
  (if (and (e/str-lit? t) (e/app? s) (r/const0? (e/app-fn s) n/string-of-list))
    (if (def-eq-core tc (whnf tc (r/string-lit->constructor t)) s) 1 -1)
    0))

(defn- unit-like? [tc t s]
  (let [tt (whnf tc (infer-only tc t)), I (e/get-app-fn tt)]
    (and (e/const? I)
         (r/non-rec-structure? (:env tc) (e/const-name I))
         (let [ind (env/lookup! (:env tc) (e/const-name I))
               ctor (env/lookup! (:env tc) (first (:ctors ind)))]
           (and (zero? (:num-fields ctor))
                (def-eq-core tc tt (infer-only tc s)))))))

(defn- def-eq-step
  "One pass of Lean's is_def_eq_core: true, false, or [t s] to compare next."
  [tc t s]
  (let [q (quick-def-eq tc t s)]
    (if-not (zero? q)
      (pos? q)
      (if (and (or (not (e/has-fvar? t)) @(:eager tc))
               (e/const? s) (= n/bool-true (e/const-name s))
               (let [w (whnf tc t)] (and (e/const? w) (= n/bool-true (e/const-name w)))))
        true
        (let [tn (r/whnf-core tc t false true)
              sn (r/whnf-core tc s false true)
              q (if (or (not (identical? tn t)) (not (identical? sn s))) (quick-def-eq tc tn sn) 0)]
          (if-not (zero? q)
            (pos? q)
            (let [q (def-eq-proof-irrel tc tn sn)]
              (if-not (zero? q)
                (pos? q)
                (let [[st tn sn] (lazy-delta tc tn sn)]
                  (cond
                    (= :tail st) [tn sn]
                    (not (zero? st)) (pos? st)
                    (and (e/const? tn) (e/const? sn) (= (e/const-name tn) (e/const-name sn))
                         (levels-eq? (e/const-levels tn) (e/const-levels sn))) true
                    (and (e/fvar? tn) (e/fvar? sn) (== (e/fvar-id tn) (e/fvar-id sn))) true
                    (and (e/proj? tn) (e/proj? sn) (= (e/proj-struct-name tn) (e/proj-struct-name sn))
                         (== (e/proj-idx tn) (e/proj-idx sn))
                         (lazy-delta-proj tc (e/proj-struct tn) (e/proj-struct sn)
                                          (e/proj-struct-name tn) (e/proj-idx tn))) true
                    :else
                    (let [tnn (r/whnf-core tc tn), snn (r/whnf-core tc sn)]
                      (if (or (not (identical? tnn tn)) (not (identical? snn sn)))
                        [tnn snn]
                        (or (def-eq-app? tc tn sn)
                            (eta-core? tc tn sn) (eta-core? tc sn tn)
                            (eta-struct-core? tc tn sn) (eta-struct-core? tc sn tn)
                            (let [q (string-lit-core tc tn sn)
                                  q (if (zero? q) (string-lit-core tc sn tn) q)]
                              (if-not (zero? q)
                                (pos? q)
                                (unit-like? tc tn sn))))))))))))))))

(defn- def-eq-core [tc t s]
  (loop [t t, s s]
    (when-not (identical? t s) (r/check-fuel! tc))
    (let [res (def-eq-step tc t s)]
      (if (vector? res) (recur (res 0) (res 1)) (boolean res)))))

(defn def-eq?
  "Are t and s definitionally equal?  Lean's is_def_eq; a success is cached
  as an ordered pair, never closed under transitivity (lean4#14806)."
  [tc t s]
  (let [res (def-eq-core tc t s)]
    (when res (cache-success! tc t s))
    res))

;; --- quotients ------------------------------------------------------------------------

(def ^:private quot-kinds
  {n/quot-name :type, n/quot-mk :ctor, n/quot-lift :lift, n/quot-ind :ind})

(defn- qpi [nm dom body] (e/pi nm dom body :default))

(defn- expected-quot-type
  "The type Lean's add_quot generates for a quotient primitive, or nil."
  [nm lps]
  (let [prop e/prop
        bv e/bvar
        app (fn [f & xs] (e/mk-apps f xs))
        rel (qpi "a" (bv 0) (qpi "a" (bv 1) prop))]
    (cond
      (#{n/quot-name n/quot-mk n/quot-ind} nm)
      (when (= 1 (count lps))
        (let [u (l/param (first lps)), su (e/sort u), quot-u (e/const n/quot-name [u])]
          (condp = nm
            n/quot-name (qpi "a" su (qpi "r" rel su))
            n/quot-mk (qpi "a" su (qpi "r" rel (qpi "a" (bv 1) (app quot-u (bv 2) (bv 1)))))
            n/quot-ind
            (let [quot-mk-u (e/const n/quot-mk [u])
                  beta-t (qpi "q" (app quot-u (bv 1) (bv 0)) prop)
                  h-t (qpi "a" (bv 2) (app (bv 1) (app quot-mk-u (bv 3) (bv 2) (bv 0))))
                  q-t (app quot-u (bv 3) (bv 2))]
              (qpi "a" su (qpi "r" rel (qpi "b" beta-t (qpi "h" h-t (qpi "q" q-t (app (bv 2) (bv 0)))))))))))
      (= n/quot-lift nm)
      (when (= 2 (count lps))
        (let [u (l/param (first lps)), v (l/param (second lps))
              su (e/sort u), sv (e/sort v)
              quot-u (e/const n/quot-name [u]), eq-v (e/const n/eq-name [v])
              f-t (qpi "a" (bv 2) (bv 1))
              rab (app (bv 4) (bv 1) (bv 0))
              eq-body (app eq-v (bv 4) (app (bv 3) (bv 2)) (app (bv 3) (bv 1)))
              h-t (qpi "a" (bv 3) (qpi "b" (bv 4) (qpi "h" rab eq-body)))
              q-t (app quot-u (bv 4) (bv 3))]
          (qpi "a" su (qpi "r" rel (qpi "b" sv (qpi "f" f-t (qpi "h" h-t (qpi "q" q-t (bv 3)))))))))
      :else nil)))

(defn- non-canonical-quot
  "Why ci is not the primitive add_quot generates under its name, or nil."
  [ci]
  (let [kind (quot-kinds (:name ci)), lps (:level-params ci)]
    (cond
      (or (not= :quot (:kind ci)) (nil? kind) (not= kind (:quot-kind ci)))
      "not a canonical quotient primitive (Quot / Quot.mk / Quot.lift / Quot.ind) of its kind"
      (or (nil? lps) (not= (count (set lps)) (count lps)))
      "universe parameters are not distinct"
      (let [expected (expected-quot-type (:name ci) lps)]
        (or (nil? expected) (not (expr-eq? (:type ci) expected))))
      "type is not the one the kernel generates for this quotient primitive")))

(defn- check-quot-eq!
  "Lean's check_eq_type: Eq.{u} : {a : Sort u} -> a -> a -> Prop, with the one constructor Eq.refl."
  [env]
  (let [fail #(throw (kernel-error :invalid-quot (str "failed to initialize quot module, " %)))
        eq (env/lookup env n/eq-name)]
    (when-not (and eq (= :induct (:kind eq)) (= 1 (count (:level-params eq))) (= 1 (count (:ctors eq))))
      (fail "environment does not have the expected `Eq` type"))
    (let [u (l/param (first (:level-params eq)))]
      (when-not (expr-eq? (:type eq) (qpi "a" (e/sort u) (qpi "a" (e/bvar 0) (qpi "b" (e/bvar 1) e/prop))))
        (fail "`Eq` has an unexpected type")))
    (let [refl (env/lookup env (first (:ctors eq)))]
      (when-not (and refl (= :ctor (:kind refl)) (= 1 (count (:level-params refl))))
        (fail "unexpected `Eq` constructor"))
      (let [v (l/param (first (:level-params refl)))
            expected (qpi "a" (e/sort v)
                          (qpi "a" (e/bvar 0)
                               (e/mk-apps (e/const n/eq-name [v]) [(e/bvar 1) (e/bvar 0) (e/bvar 0)])))]
        (when-not (expr-eq? (:type refl) expected)
          (fail "unexpected type for the `Eq` constructor"))))))

(defn- quot-refs [x]
  (case (int (e/tag x))
    2 (if (quot-kinds (e/const-name x)) #{(e/const-name x)} #{})
    3 (into (quot-refs (e/app-fn x)) (quot-refs (e/app-arg x)))
    (4 5) (into (quot-refs (e/binder-type x)) (quot-refs (e/binder-body x)))
    #{}))

(defn- add-quot [env ci]
  (when (env/lookup env (:name ci))
    (throw (kernel-error :already-declared (str "`" (:name ci) "` is already declared") {:name (:name ci)})))
  (when-let [why (non-canonical-quot ci)]
    (throw (kernel-error :invalid-quot (str "invalid quotient declaration `" (:name ci) "`: " why) {:name (:name ci)})))
  (check-quot-eq! env)
  (doseq [ref (disj (quot-refs (:type ci)) (:name ci))]
    (let [rc (env/lookup env ref)]
      (when (or (nil? rc) (non-canonical-quot rc))
        (throw (kernel-error :invalid-quot
                             (str "invalid quotient declaration `" (:name ci) "`: refers to " ref
                                  ", which is not an admitted quotient primitive")
                             {:name (:name ci)})))))
  (let [env' (env/add-constant env ci)]
    (if (every? (fn [nm] (let [q (env/lookup env' nm)] (and q (nil? (non-canonical-quot q))))) (keys quot-kinds))
      (env/enable-quot env')
      env')))

;; --- declarations ------------------------------------------------------------------------

(defn- check-no-fvar!
  "Lean's check_no_metavar_no_fvar: a declaration is closed and holds no
  metavariable, of an expression or a universe."
  [nm x]
  (when (e/has-mvar? x)
    (throw (kernel-error :has-mvar (str "declaration `" nm "` has metavariables") {:name nm})))
  (when (e/has-fvar? x)
    (throw (kernel-error :has-fvar (str "declaration `" nm "` has free variables") {:name nm}))))

(defn- check-constant-val!
  "Lean's check_constant_val: a fresh name, distinct universe parameters, a
  closed type that is a type."
  [env ci tc]
  (let [nm (:name ci), lps (:level-params ci)]
    (when (env/lookup env nm)
      (throw (kernel-error :already-declared (str "`" nm "` is already declared") {:name nm})))
    (when-not (sequential? lps)
      (throw (kernel-error :no-level-params (str "declaration `" nm "` has no universe parameter list") {:name nm})))
    (when-let [dup (first (for [[p k] (frequencies lps) :when (> k 1)] p))]
      (throw (kernel-error :duplicate-level-param
                           (str "duplicate universe level parameter `" dup "` in `" nm "`")
                           {:name nm :param dup})))
    (check-no-fvar! nm (:type ci))
    (ensure-sort tc (check tc (:type ci)))))

(defn- check-value! [tc ci]
  (let [nm (:name ci), v (:value ci)]
    (when (nil? v)
      (throw (kernel-error :no-value (str "declaration `" nm "` has no value") {:name nm})))
    (check-no-fvar! nm v)
    (let [inferred (check tc v)]
      (when-not (def-eq? tc inferred (:type ci))
        (throw (kernel-error :value-type-mismatch
                             (str "declaration `" nm "`: the value's type does not match the declared type"
                                  "\n  inferred: " inferred "\n  declared: " (:type ci))
                             {:name nm :inferred inferred :declared (:type ci)}))))))

(defn- admission-safety
  "The safety Lean checks a declaration under: only an unsafe one is checked
  as unsafe (environment::add_definition checks a partial definition with a
  safe checker; partial references go through add-mutual)."
  [ci]
  (case (:kind ci)
    :def (if (= :unsafe (:safety ci)) :unsafe :safe)
    :axiom (if (:unsafe? ci) :unsafe :safe)
    :safe))

(defn- primitive-ops
  "The checker operations writ.kernel.primitive checks a primitive with."
  [tc]
  {:env (:env tc)
   :check #(check tc %)
   :infer #(infer-only tc %)
   :def-eq? #(def-eq? tc %1 %2)
   :whnf #(whnf tc %)
   :whnf-core #(r/whnf-core tc %)
   :unfold #(r/unfold-definition tc %)
   :prop? #(prop? tc %)
   :local! (fn [nm type] (e/fvar (push-local! tc nm type :default)))})

(defn add-decl
  "env with decl (an :axiom :def :thm :opaque or :quot declaration, the
  shape writ.kernel.env documents) checked and added.  A rejection throws
  ex-info with :kernel/error.  Options: :fuel, a step budget."
  ([env decl] (add-decl env decl {}))
  ([env decl {:keys [fuel]}]
   (case (:kind decl)
     (:induct :ctor :rec)
     (throw (kernel-error :not-supported
                          (str "inductive declarations are admitted through the inductive checker: " (:name decl))
                          {:name (:name decl)}))
     :quot (add-quot env decl)
     (:axiom :def :thm :opaque)
     (let [safety (admission-safety decl)
           tc (mk-tc env {:fuel fuel :safety safety :lparams (:level-params decl)})]
       (when-not (= :def (:kind decl)) (prim/refuse-name! (:name decl)))
       (check-constant-val! env decl tc)
       (when (and (= :thm (:kind decl)) (not (prop? tc (:type decl))))
         (throw (kernel-error :theorem-not-prop (str "theorem `" (:name decl) "`: its type is not a proposition")
                              {:name (:name decl)})))
       (when-not (= :axiom (:kind decl))
         (let [tc (if (and (= :def (:kind decl)) (= :unsafe safety))
                    ;; an unsafe definition may refer to itself
                    (mk-tc (env/add-constant env decl)
                           {:fuel-cell (:fuel tc) :safety safety :lparams (:level-params decl)})
                    tc)]
           (check-value! tc decl)))
       (when (and (= :def (:kind decl)) (prim/primitive? (:name decl)))
         ;; after the value is checked, as lean4lean does: the equations are about well-typed terms
         (prim/check-def! (primitive-ops (mk-tc env {:fuel-cell (:fuel tc) :lparams []})) decl))
       (env/add-constant env decl))
     (throw (kernel-error :invalid-declaration (str "unknown declaration kind " (:kind decl)) {:decl decl})))))

(defn add-mutual
  "env with defs, a mutual block of unsafe or partial definitions, checked
  and added together, as Lean's environment::add_mutual: every header is
  checked first, then all are added, then every value is checked against
  its type with the whole block in scope.  Options: :fuel."
  ([env defs] (add-mutual env defs {}))
  ([env defs {:keys [fuel]}]
   (when (empty? defs)
     (throw (kernel-error :invalid-declaration "invalid empty mutual definition")))
   (when-not (every? #(= :def (:kind %)) defs)
     (throw (kernel-error :invalid-declaration "invalid mutual definition, every declaration must be a definition")))
   (let [safety (or (:safety (first defs)) :safe)]
     (when (= :safe safety)
       (throw (kernel-error :invalid-declaration
                            "invalid mutual definition, declarations in a mutual block must be unsafe or partial")))
     (let [fuel-cell (volatile! fuel)]
       (doseq [d defs]
         (prim/refuse-name! (:name d))
         (when-not (= safety (or (:safety d) :safe))
           (throw (kernel-error :invalid-declaration
                                "invalid mutual definition, declarations must have the same safety annotation"
                                {:name (:name d)})))
         ;; check_constant_val against env as it was: a header cannot see the block
         (check-constant-val! env d (mk-tc env {:fuel-cell fuel-cell :safety safety :lparams (:level-params d)})))
       (let [env' (reduce env/add-constant env defs)]
         (doseq [d defs]
           (check-value! (mk-tc env' {:fuel-cell fuel-cell :safety safety :lparams (:level-params d)}) d))
         env')))))
