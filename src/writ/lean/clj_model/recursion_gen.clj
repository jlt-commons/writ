(ns writ.lean.clj-model.recursion-gen
  "Template generalisation and conservation invariants for recursive conformance proofs
   (writ.lean.clj-model.recursion).

   When exact template discovery diverges on a scalar accumulator (e.g. `vlong 0 -> 1 -> 2`
   for `(<= 0 (cnt-to xs 0))` or `count-of`) or fails because a fixed context counter/list
   needs a linear conservation invariant (`(= (cnt-to xs 0) (count xs))`,
   `(= (down-acc n 0) n)`), this namespace detects the diverging positions from the step
   probes and synthesises ordered candidate generalisation plans with guarded templates."
  (:require [clojure.set :as set]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]))

;; ── Shared expressions ──────────────────────────────────────────────────────────────────

(defn nm [s] (name/from-string s))
(defn c [s] (e/const' (nm s) []))
(def l1 (lvl/succ lvl/zero))
(def V (c "CljM.V"))
(def NatT (c "Nat"))
(def IntT (c "Int"))
(def int-zero (e/app (c "Int.ofNat") (e/lit-nat 0)))
(def int-one (e/app (c "Int.ofNat") (e/lit-nat 1)))

(defn int-of-nat [n] (e/app (c "Int.ofNat") n))
(defn int-to-nat [x] (e/app (c "Int.toNat") x))

(defn nat-add [a b]
  (e/app* (e/const' (nm "HAdd.hAdd") [lvl/zero lvl/zero lvl/zero]) NatT NatT NatT
          (e/app* (e/const' (nm "instHAdd") [lvl/zero]) NatT (c "instAddNat")) a b))

(defn nat-lit [n]
  (e/app* (e/const' (nm "OfNat.ofNat") [lvl/zero]) NatT (e/lit-nat n)
          (e/app (c "instOfNatNat") (e/lit-nat n))))

(defn int-le [a b]
  (e/app* (e/const' (nm "LE.le") [lvl/zero]) IntT (c "Int.instLEInt") a b))

(defn int-eq [a b]
  (e/app* (e/const' (nm "Eq") [l1]) IntT a b))

(defn int-add [a b]
  (e/app* (e/const' (nm "HAdd.hAdd") [lvl/zero lvl/zero lvl/zero]) IntT IntT IntT
          (e/app* (e/const' (nm "instHAdd") [lvl/zero]) IntT (c "Int.instAdd")) a b))

(defn int-sub [a b]
  (e/app* (e/const' (nm "HSub.hSub") [lvl/zero lvl/zero lvl/zero]) IntT IntT IntT
          (e/app* (e/const' (nm "instHSub") [lvl/zero]) IntT (c "Int.instSub")) a b))

(def scalar-ctor-type
  {"CljM.V.vlong" IntT
   "CljM.V.vstr" (c "String")
   "CljM.V.vbool" (c "Bool")})

(defn const-app? [x s n]
  (let [[h args] (e/get-app-fn-args x)]
    (when (and (e/const? h) (= s (name/->string (e/const-name h))) (= n (count args))) args)))

(defn nat-to-int-arg
  "If `x` is `Int.ofNat n` or `@Nat.cast Int instNatCastInt n`, return `n`; else nil."
  [x]
  (or (first (const-app? x "Int.ofNat" 1))
      (when-let [[ty _ n] (const-app? x "Nat.cast" 3)]
        (when (= ty IntT) n))))

(defn fvars-in
  "The fvar ids occurring in `x`, in first-occurrence order."
  [x]
  (let [out (java.util.LinkedHashSet.)
        seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (case (e/tag x)
                  :fvar (.add out (e/fvar-id x))
                  :app (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  :forall (do (walk (e/forall-type x)) (walk (e/forall-body x)))
                  :let (do (walk (e/let-type x)) (walk (e/let-value x)) (walk (e/let-body x)))
                  :proj (walk (e/proj-struct x))
                  :mdata (walk (e/mdata-expr x))
                  nil)))]
      (walk x))
    (vec out)))

(defn replace-fvars
  "`x` with every fvar whose id is in `m` replaced by `(m id)` in one pass."
  [x m]
  (if (empty? m)
    x
    (letfn [(go [x]
              (case (e/tag x)
                :fvar (get m (e/fvar-id x) x)
                :app (let [f (go (e/app-fn x)) a (go (e/app-arg x))]
                       (if (and (identical? f (e/app-fn x)) (identical? a (e/app-arg x))) x (e/app f a)))
                :lam (let [t (go (e/lam-type x)) b (go (e/lam-body x))]
                       (if (and (identical? t (e/lam-type x)) (identical? b (e/lam-body x))) x
                           (e/lam (e/lam-name x) t b (e/lam-info x))))
                :forall (let [t (go (e/forall-type x)) b (go (e/forall-body x))]
                          (if (and (identical? t (e/forall-type x)) (identical? b (e/forall-body x))) x
                              (e/forall' (e/forall-name x) t b (e/forall-info x))))
                x))]
      (go x))))

(defn replace-subterm
  "`x` with every subterm equal to `old` replaced by `new` (an fvar, so no binder shifting)."
  [x old new]
  (letfn [(go [x]
            (if (= x old)
              new
              (case (e/tag x)
                :app (let [f (go (e/app-fn x)) a (go (e/app-arg x))]
                       (if (and (identical? f (e/app-fn x)) (identical? a (e/app-arg x))) x (e/app f a)))
                :lam (let [t (go (e/lam-type x)) b (go (e/lam-body x))]
                       (if (and (identical? t (e/lam-type x)) (identical? b (e/lam-body x))) x
                           (e/lam (e/lam-name x) t b (e/lam-info x))))
                :forall (let [t (go (e/forall-type x)) b (go (e/forall-body x))]
                          (if (and (identical? t (e/forall-type x)) (identical? b (e/forall-body x))) x
                              (e/forall' (e/forall-name x) t b (e/forall-info x))))
                x)))]
    (go x)))

(defn template-key
  "A template up to the names of its variables."
  [{:keys [vars args guards]}]
  (let [ids (mapv first vars)]
    [(mapv #(nth % 2) vars)
     (mapv #(e/abstract-many % ids) args)
     (mapv #(e/abstract-many % ids) (or guards []))]))

;; ── Scalar & list shape helpers ─────────────────────────────────────────────────────────

(defn- zero-int? [x]
  (or (when-let [[n] (const-app? x "Int.ofNat" 1)] (and (e/lit-nat? n) (zero? (e/lit-nat-val n))))
      (when-let [[_ n _] (const-app? x "OfNat.ofNat" 3)] (and (e/lit-nat? n) (zero? (e/lit-nat-val n))))))

(defn- list-length-app [elem-ty xs]
  (e/app* (e/const' (nm "List.length") [lvl/zero]) elem-ty xs))

(defn- chain-len-nat [x]
  (cond
    (and (e/const? x) (= "CljM.V.vnil" (name/->string (e/const-name x)))) (nat-lit 0)
    (const-app? x "CljM.V.vcons" 2)
    (when-let [rest-len (chain-len-nat (second (const-app? x "CljM.V.vcons" 2)))]
      (nat-add (nat-lit 1) rest-len))
    (const-app? x "CljM.lchain" 1)
    (let [ys (e/app-arg x)]
      (if-let [[a _ _ xs] (const-app? ys "List.map" 4)]
        (list-length-app a xs)
        (list-length-app V ys)))
    (const-app? x "CljM.encListC" 3)
    (let [[a _ xs] (const-app? x "CljM.encListC" 3)]
      (list-length-app a xs))
    :else nil))

(defn list-len-expr [arg]
  (cond
    (and (e/const? arg) (= "CljM.V.vnil" (name/->string (e/const-name arg)))) int-zero
    (or (const-app? arg "CljM.V.vvec" 1) (const-app? arg "CljM.V.vlist" 1))
    (some-> (chain-len-nat (e/app-arg arg)) int-of-nat)
    (const-app? arg "CljM.V.vlseq" 2)
    (some-> (chain-len-nat (second (const-app? arg "CljM.V.vlseq" 2))) int-of-nat)
    :else nil))

(defn- walk-ctx-list [ctx-ids x]
  (cond
    (const-app? x "CljM.V.vcons" 2) (walk-ctx-list ctx-ids (second (const-app? x "CljM.V.vcons" 2)))
    (const-app? x "CljM.lchain" 1)
    (let [ys (e/app-arg x)]
      (if-let [[a _ _ xs] (const-app? ys "List.map" 4)]
        (when (and (e/fvar? xs) (ctx-ids (e/fvar-id xs))) {:ctx-id (e/fvar-id xs) :elem-ty a})
        (when (and (e/fvar? ys) (ctx-ids (e/fvar-id ys))) {:ctx-id (e/fvar-id ys) :elem-ty V})))
    (const-app? x "CljM.encListC" 3)
    (let [[a _ xs] (const-app? x "CljM.encListC" 3)]
      (when (and (e/fvar? xs) (ctx-ids (e/fvar-id xs))) {:ctx-id (e/fvar-id xs) :elem-ty a}))
    :else nil))

(defn- ctx-list-in-arg [ctx arg]
  (let [ctx-ids (set (map first ctx))]
    (cond
      (or (const-app? arg "CljM.V.vvec" 1) (const-app? arg "CljM.V.vlist" 1))
      (walk-ctx-list ctx-ids (e/app-arg arg))
      (const-app? arg "CljM.V.vlseq" 2)
      (walk-ctx-list ctx-ids (second (const-app? arg "CljM.V.vlseq" 2)))
      :else nil)))

(defn- arg-key [{:keys [vars args]} i]
  (let [arg (nth args i)
        used (set (fvars-in arg))
        vs (filterv (fn [[id]] (used id)) vars)]
    [(mapv #(nth % 2) vs) (e/abstract-many arg (mapv first vs))]))

(defn- scalar-ctor-of [arg]
  (when (e/app? arg)
    (let [[h args] (e/get-app-fn-args arg)]
      (when (and (e/const? h) (= 1 (count args)))
        (let [n (name/->string (e/const-name h))]
          (when (contains? scalar-ctor-type n) n))))))

(defn- bare-scalar-var? [{:keys [vars args]} i]
  (let [arg (nth args i)
        vset (set (map first vars))]
    (boolean
     (when-let [ct (scalar-ctor-of arg)]
       (let [payload (e/app-arg arg)]
         (or (and (e/fvar? payload) (vset (e/fvar-id payload)))
             (when-let [inner (and (= ct "CljM.V.vlong") (nat-to-int-arg payload))]
               (and (e/fvar? inner) (vset (e/fvar-id inner))))))))))

;; ── Divergence detection ────────────────────────────────────────────────────────────────

(defn- pair-divergence [old-tm ntm matched-set]
  (let [k (count (:args old-tm))
        diff (keep (fn [i]
                     (when-not (or (= (arg-key old-tm i) (arg-key ntm i))
                                   (and matched-set (contains? matched-set i)))
                       i))
                   (range k))]
    (when (and (seq diff)
               (every? (fn [i]
                         (let [c1 (scalar-ctor-of (nth (:args old-tm) i))
                               c2 (scalar-ctor-of (nth (:args ntm) i))]
                           (and c1 (= c1 c2) (not (bare-scalar-var? old-tm i)))))
                       diff))
      (into {} (map (fn [i] [i (scalar-ctor-of (nth (:args old-tm) i))]) diff)))))

(defn diverging-info
  "Detect when any new call entry matches an existing template on all non-scalar positions
   while changing one or more non-variable scalar positions. Returns {:gen-from :div-pos} or nil."
  [templates new-entries]
  (let [matches
        (for [{:keys [tm from-tm probe]} new-entries
              [j old-tm] (map-indexed vector templates)
              :let [mset (when (= (template-key old-tm) (template-key from-tm)) (:matched probe))
                    d (pair-divergence old-tm tm mset)]
              :when d]
          {:gen-from j :div-pos d})]
    (when (seq matches)
      {:gen-from (apply min (map :gen-from matches))
       :div-pos (apply merge (map :div-pos matches))})))

(defn fallback-div-pos
  "Fallback scan when template discovery hits `max-rounds`: any position holding a single
   scalar constructor with multiple distinct non-variable payloads across templates and calls."
  [templates new-entries]
  (let [all-tms (into (vec templates) (map :tm new-entries))
        k (count (:args (first templates)))]
    (into {}
          (keep (fn [i]
                  (let [ctors (keep #(scalar-ctor-of (nth (:args %) i)) all-tms)
                        keys-i (distinct (keep #(when (scalar-ctor-of (nth (:args %) i)) (arg-key % i)) all-tms))]
                    (when (and (seq ctors) (= 1 (count (distinct ctors)))
                               (> (count keys-i) 1)
                               (not-any? #(bare-scalar-var? % i) templates))
                      [i (first ctors)]))))
                (range k))))

(defn merge-vlong-probes [entries]
  (let [by-pos (reduce (fn [acc {:keys [probe]}]
                         (reduce (fn [a [i p]] (update a i (fnil conj []) p))
                                 acc (:vlong probe)))
                       {} entries)]
    (update-vals by-pos
                 (fn [ps]
                   {:nondec? (every? :nondec? ps)
                    :noninc? (every? :noninc? ps)
                    :nonneg? (every? :nonneg? ps)
                    :plus1? (every? :plus1? ps)
                    :minus1? (every? :minus1? ps)}))))

;; ── Candidate plan synthesis ────────────────────────────────────────────────────────────

(defn- ctx-vlong-exprs [templates ctx pos]
  (let [fixed (set (map first ctx))]
    (distinct (keep (fn [tm]
                      (when-let [[e] (const-app? (nth (:args tm) pos) "CljM.V.vlong" 1)]
                        (when (every? fixed (fvars-in e)) e)))
                    templates))))

(defn- first-vlong-expr [templates ctx pos] (first (ctx-vlong-exprs templates ctx pos)))

(defn- unique-vlong-expr [templates ctx pos]
  (let [es (ctx-vlong-exprs templates ctx pos)]
    (when (= 1 (count es)) (first es))))

(defn- guard-options-for-pos [nonneg-fn e0 pinfo]
  (let [{:keys [nondec? noninc? nonneg?]} pinfo
        e0-nn? (and e0 (nonneg-fn e0))
        e0-z? (and e0 (zero-int? e0))]
    (cond
      (and nondec? (not noninc?) e0)
      [(fn [a] [(int-le e0 a)]) (fn [_] [])]

      (and noninc? (not nondec?) e0)
      (if (and nonneg? e0-nn? (not e0-z?))
        [(fn [a] [(int-le int-zero a) (int-le a e0)]) (fn [a] [(int-le a e0)]) (fn [_] [])]
        [(fn [a] [(int-le a e0)]) (fn [_] [])])

      (and nonneg? (or (nil? e0) e0-nn?))
      [(fn [a] [(int-le int-zero a)]) (fn [_] [])]

      :else
      [(fn [_] [])])))

(defn- build-scalar-plan [div-pos gen-from guard-fns & [extra]]
  (merge {:gen-from gen-from
          :scalar (into {} (map (fn [[pos ctor]]
                                  [pos {:ctor ctor
                                        :type (scalar-ctor-type ctor)
                                        :guard-fn (get guard-fns pos)}])
                                div-pos))}
         extra))

(defn- shifted-step-plan
  "When divergence occurs in Round 0 (`gen-from = 0`) with a `+1`/`-1` step from `e0`, a plan
   that keeps the entry template(s) exact at `e0` and guards all subsequent templates with
   `e0 + 1 ≤ a` (or `a ≤ e0 - 1`), e.g. `(=> (seq xs) (<= 1 (cnt-to xs 0)))` on `:seq`."
  [ctx templates div-pos probes]
  (let [gfns (into {}
                   (keep (fn [[pos ctor]]
                           (when (= ctor "CljM.V.vlong")
                             (when-let [e0 (first-vlong-expr templates ctx pos)]
                               (let [{:keys [plus1? minus1?]} (get probes pos)]
                                 (cond
                                   plus1? [pos (fn [a] [(int-le (int-add e0 int-one) a)])]
                                   minus1? [pos (fn [a] [(int-le a (int-sub e0 int-one))])])))))
                         div-pos))]
    (when (seq gfns)
      (build-scalar-plan div-pos 0 gfns {:keep-init? true}))))

(defn- scalar-gen-plans [nonneg-fn ctx templates div-pos gen-from probes]
  (let [pos-opts (fn [from-idx]
                   (into {}
                         (map (fn [[pos ctor]]
                                [pos (if (= ctor "CljM.V.vlong")
                                       (let [e0 (if (pos? from-idx)
                                                  (unique-vlong-expr (drop from-idx templates) ctx pos)
                                                  (first-vlong-expr templates ctx pos))]
                                         (guard-options-for-pos nonneg-fn e0 (get probes pos)))
                                       [(fn [_] [])])])
                              div-pos)))
        plans-for (fn [from-idx]
                    (let [opts (pos-opts from-idx)
                          n (apply max 1 (map count (vals opts)))]
                      (mapv (fn [tier]
                              (build-scalar-plan
                               div-pos from-idx
                               (into {} (map (fn [[pos os]] [pos (nth os (min tier (dec (count os))))]) opts))))
                            (range n))))
        tight (when (and (pos? gen-from)
                         (every? (fn [[pos ctor]]
                                   (or (not= ctor "CljM.V.vlong")
                                       (some? (unique-vlong-expr (drop gen-from templates) ctx pos))))
                                 div-pos))
                [(first (plans-for gen-from))])
        shifted (when (zero? gen-from)
                  (when-let [p (shifted-step-plan ctx templates div-pos probes)] [p]))
        full (plans-for 0)]
    (vec (concat tight full shifted))))

(defn- rels-set [v]
  (cond (set? v) v
        (keyword? v) #{v}
        :else #{}))

(defn consistent-pair-rels
  "Aggregate pair relations across branch `entries` without branch-order bias: for each pair
   `[p0 p1]` mentioned in any entry's `:pair-rel`, keep only the relations preserved by every
   entry that modifies `p0` or `p1` (entries leaving both untouched preserve any relation on
   them). Returns deterministically sorted `[[p0 p1] rel]` pairs."
  [entries]
  (let [pairs (sort (distinct (mapcat (comp keys :pair-rel :probe) entries)))]
    (vec
     (for [[p0 p1 :as pair] pairs
           :let [touching (filter (fn [{:keys [probe]}]
                                    (let [vl (:vlong probe)
                                          pr (:pair-rel probe)]
                                      (or (contains? vl p0)
                                          (contains? vl p1)
                                          (contains? pr pair))))
                                  entries)
                 rel-sets (map #(rels-set (get-in % [:probe :pair-rel pair])) touching)
                 common (when (seq rel-sets)
                          (reduce set/intersection rel-sets))]
           rel (sort common)]
       [pair rel]))))

(defn- pair-conservation-plans [nonneg-fn ctx init-templates entries]
  (let [vprobes (merge-vlong-probes entries)
        pair-rels (consistent-pair-rels entries)]
    (vec
     (for [[[p0 p1] rel] pair-rels
           :let [e0 (first-vlong-expr init-templates ctx p0)
                 e1 (first-vlong-expr init-templates ctx p1)]
           :when (and e0 e1)
           :let [nn0? (and (:nonneg? (get vprobes p0)) (nonneg-fn e0))
                 nn1? (and (:nonneg? (get vprobes p1)) (nonneg-fn e1))
                 rhs (if (= rel :sum) (int-add e1 e0) (int-sub e1 e0))
                 rel-fn (fn [tm]
                          (when-let [[a0] (const-app? (nth (:args tm) p0) "CljM.V.vlong" 1)]
                            (when-let [[a1] (const-app? (nth (:args tm) p1) "CljM.V.vlong" 1)]
                              [(int-eq (if (= rel :sum) (int-add a1 a0) (int-sub a1 a0)) rhs)])))]]
       {:gen-from 0
        :scalar {p0 {:ctor "CljM.V.vlong" :type IntT :guard-fn (when nn0? (fn [a] [(int-le int-zero a)]))}
                 p1 {:ctor "CljM.V.vlong" :type IntT :guard-fn (when nn1? (fn [a] [(int-le int-zero a)]))}}
        :rel-guard-fn rel-fn}))))

(defn- list-conservation-plans [ctx init-templates entries]
  (let [vprobes (merge-vlong-probes entries)
        k (count (:args (first init-templates)))]
    (vec
     (for [p-lst (range k)
           :let [linfo (some #(ctx-list-in-arg ctx (nth (:args %) p-lst)) init-templates)
                 L0 (some #(list-len-expr (nth (:args %) p-lst)) init-templates)]
           :when (and linfo L0)
           [p-acc {:keys [plus1? minus1?]}] vprobes
           :when (and (not= p-lst p-acc) (or plus1? minus1?))
           :let [e-acc (first-vlong-expr init-templates ctx p-acc)]
           :when e-acc
           :let [rhs (if plus1? (int-add e-acc L0) (int-sub e-acc L0))
                 rel-fn (fn [tm]
                          (when-let [[a-acc] (const-app? (nth (:args tm) p-acc) "CljM.V.vlong" 1)]
                            (when-let [L (list-len-expr (nth (:args tm) p-lst))]
                              [(int-eq (if plus1? (int-add a-acc L) (int-sub a-acc L)) rhs)])))]]
       {:gen-from 0
        :list-ctx (assoc linfo :pos p-lst)
        :scalar {p-acc {:ctor "CljM.V.vlong" :type IntT :guard-fn nil}}
        :rel-guard-fn rel-fn}))))

(defn candidate-plans
  "Build ordered `{:templates :split-keys :plan}` candidates for a group that did not close
   under exact templates."
  [nonneg-fn ctx init-templates res]
  (let [entries (or (:entries res) [])
        round0 (or (:round0-new res) [])
        templates (or (:templates res) init-templates)
        split-keys (or (:split-keys res) #{})
        vprobes (merge-vlong-probes entries)
        div (or (:diverged res)
                (when-let [d (and (:calls res) (seq (fallback-div-pos templates entries)))]
                  {:gen-from 0 :div-pos d}))
        scalar-plans (when div
                       (mapv (fn [p] {:templates templates :split-keys split-keys :plan p})
                             (scalar-gen-plans nonneg-fn ctx templates (:div-pos div) (:gen-from div) vprobes)))
        cons-plans (mapv (fn [p] {:templates init-templates :split-keys #{} :plan p})
                         (concat (pair-conservation-plans nonneg-fn ctx init-templates round0)
                                 (list-conservation-plans ctx init-templates round0)))]
    (vec (concat scalar-plans cons-plans))))

;; ── Applying a plan to templates ────────────────────────────────────────────────────────

(defn- generalize-list-ctx [fresh-id tm {:keys [pos ctx-id elem-ty]}]
  (let [arg (nth (:args tm) pos)]
    (if (some #{ctx-id} (fvars-in arg))
      (let [lid (fresh-id)
            lty (e/app (e/const' (nm "List") [lvl/zero]) elem-ty)
            arg' (replace-subterm arg (e/fvar ctx-id) (e/fvar lid))]
        [(assoc (:args tm) pos arg') (conj (vec (:vars tm)) [lid (str "xs" pos) lty])])
      [(:args tm) (vec (:vars tm))])))

(defn generalize-template
  "Generalise template `tm` according to `plan` using `fresh-id` for new template variables."
  [fresh-id tm {:keys [scalar list-ctx rel-guard-fn]}]
  (let [[args vars] (if list-ctx
                      (generalize-list-ctx fresh-id tm list-ctx)
                      [(:args tm) (vec (:vars tm))])
        [args vars guards]
        (reduce (fn [[args vars guards] [pos {:keys [ctor type guard-fn]}]]
                  (let [arg (nth args pos)]
                    (if (const-app? arg ctor 1)
                      (let [vid (fresh-id)
                            vexpr (e/fvar vid)]
                        [(assoc args pos (e/app (c ctor) vexpr))
                         (conj vars [vid (str "acc" pos) type])
                         (if guard-fn (into guards (guard-fn vexpr)) guards)])
                      [args vars guards])))
                [args vars (vec (:guards tm))]
                scalar)
        used (set (mapcat fvars-in args))
        tm' {:vars (filterv (fn [[id]] (used id)) vars) :args args :guards guards}]
    (if rel-guard-fn (update tm' :guards into (rel-guard-fn tm')) tm')))

(defn apply-plan-to-templates
  "Apply `plan` to `templates`, deduplicating by `template-key`."
  [fresh-id templates plan]
  (if (:keep-init? plan)
    (vec templates)
    (let [gen-from (or (:gen-from plan) 0)
          tms (map-indexed (fn [i tm] (if (>= i gen-from) (generalize-template fresh-id tm plan) tm)) templates)]
      (vec (vals (into {} (map (juxt template-key identity)) tms))))))
