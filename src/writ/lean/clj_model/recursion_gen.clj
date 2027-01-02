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
            [writ.lean.name :as name]
            [writ.lean.tactic.match-eqns :as match-eqns]))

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

(defn int-lit [n]
  (if (neg? n)
    (e/app (c "Int.negSucc") (e/lit-nat (dec' (-' n))))
    (e/app (c "Int.ofNat") (e/lit-nat n))))

(defn int-lit-val
  "Integer value of an `Int` literal (`Int.ofNat k`, `OfNat.ofNat Int k _`, `Int.negSucc k`,
   or `Neg.neg Int _ l`), or nil."
  [x]
  (or (when-let [[n] (const-app? x "Int.ofNat" 1)] (when (e/lit-nat? n) (e/lit-nat-val n)))
      (when-let [[n] (const-app? x "Int.negSucc" 1)] (when (e/lit-nat? n) (-' -1 (e/lit-nat-val n))))
      (when-let [[ty n _] (const-app? x "OfNat.ofNat" 3)]
        (when (and (= ty IntT) (e/lit-nat? n)) (e/lit-nat-val n)))
      (when-let [[ty _ inner] (const-app? x "Neg.neg" 3)]
        (when (= ty IntT) (some-> (int-lit-val inner) -')))))

(defn- closed-vlong [x]
  (when-let [[e] (const-app? x "CljM.V.vlong" 1)]
    (when-not (e/has-loose-bvars? e) e)))

(defn- bvar-at? [x depth]
  (and (e/bvar? x) (= depth (e/bvar-idx x))))

(defn- match-vlong-cmp [x depth]
  (let [[h args] (e/get-app-fn-args x)
        hn (when (e/const? h) (name/->string (e/const-name h)))]
    (when (= 2 (count args))
      (let [[a b] args]
        (cond
          (#{"CljM.eq" "CljM.eqS" "CljM.numEq"} hn)
          (cond
            (bvar-at? a depth) (closed-vlong b)
            (bvar-at? b depth) (closed-vlong a)
            :else nil)
          (#{"CljM.eqLong" "CljM.numEqL"} hn)
          (when (and (bvar-at? b depth) (not (e/has-loose-bvars? a))) a)
          :else nil)))))

(defn- find-vlong-cmp [x depth]
  (or (match-vlong-cmp x depth)
      (case (e/tag x)
        :app (or (find-vlong-cmp (e/app-fn x) depth) (find-vlong-cmp (e/app-arg x) depth))
        :lam (or (find-vlong-cmp (e/lam-type x) depth) (find-vlong-cmp (e/lam-body x) (inc depth)))
        :forall (or (find-vlong-cmp (e/forall-type x) depth) (find-vlong-cmp (e/forall-body x) (inc depth)))
        nil)))

(defn- bind-cont-for [x r-id]
  (let [[h args] (e/get-app-fn-args x)]
    (when (and (e/const? h) (= "Option.bind" (name/->string (e/const-name h))) (>= (count args) 2))
      (let [scrut (nth args (- (count args) 2))
            cont (peek args)]
        (when (and (e/fvar? scrut) (= r-id (e/fvar-id scrut)) (e/lam? cont))
          (e/lam-body cont))))))

(defn extract-vlong-eq-target
  "If `q-body` binds `r-id` (`Option.bind (fvar r-id) (fun v => …)`) and compares `v` with a
   closed `CljM.V.vlong E` via `CljM.eq`/`CljM.eqS`/`CljM.numEq`/`CljM.eqLong`/`CljM.numEqL`,
   return `E`; else nil."
  [q-body r-id]
  (if-let [body (bind-cont-for q-body r-id)]
    (find-vlong-cmp body 0)
    (case (e/tag q-body)
      :app (or (extract-vlong-eq-target (e/app-fn q-body) r-id)
               (extract-vlong-eq-target (e/app-arg q-body) r-id))
      :lam (or (extract-vlong-eq-target (e/lam-type q-body) r-id)
               (extract-vlong-eq-target (e/lam-body q-body) r-id))
      :forall (or (extract-vlong-eq-target (e/forall-type q-body) r-id)
                  (extract-vlong-eq-target (e/forall-body q-body) r-id))
      nil)))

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

(defn template-key
  "A template up to the names of its variables."
  [{:keys [vars args guards]}]
  (let [ids (mapv first vars)]
    [(mapv #(nth % 2) vars)
     (mapv #(e/abstract-many % ids) args)
     (mapv #(e/abstract-many % ids) (or guards []))]))

(defn distinct-templates
  "`tms` without those equal to an earlier one up to variable names, in order."
  [tms]
  (second (reduce (fn [[seen out :as acc] tm]
                    (let [k (template-key tm)]
                      (if (seen k) acc [(conj seen k) (conj out tm)])))
                  [#{} []] tms)))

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

(defn- linear-offset
  "If `x` equals `base + c` (or `base - (-c)` or `base`), return `c`; else nil."
  [x base]
  (cond
    (= x base) 0
    (const-app? x "HAdd.hAdd" 6)
    (let [[_ _ _ _ a b] (const-app? x "HAdd.hAdd" 6)]
      (cond
        (= a base) (int-lit-val b)
        (= b base) (int-lit-val a)
        :else nil))
    (const-app? x "HSub.hSub" 6)
    (let [[_ _ _ _ a b] (const-app? x "HSub.hSub" 6)]
      (when (= a base) (some-> (int-lit-val b) -')))
    :else nil))

(defn- int-delta
  "Syntactic constant shift of a `vlong` step argument (`fvar` -> 0, `fvar + k` -> k,
   `fvar - k` -> -k), or nil."
  [arg]
  (when-let [[x] (const-app? arg "CljM.V.vlong" 1)]
    (cond
      (e/fvar? x) 0
      (const-app? x "HAdd.hAdd" 6)
      (let [[_ _ _ _ a b] (const-app? x "HAdd.hAdd" 6)]
        (cond
          (e/fvar? a) (int-lit-val b)
          (e/fvar? b) (int-lit-val a)
          :else nil))
      (const-app? x "HSub.hSub" 6)
      (let [[_ _ _ _ a b] (const-app? x "HSub.hSub" 6)]
        (when (e/fvar? a) (some-> (int-lit-val b) -')))
      :else nil)))

(defn- quot-guard-expr
  "Build `a-acc + Int.tdiv (c + a-cnt) denom = rhs` (putting positive literal `c` on the left
   so Lean's `Nat.add` — structurally recursive on its second argument — never unfolds a huge
   literal `c` during `whnf`)."
  [{:keys [denom rhs e-acc]} a-cnt a-acc c-off]
  (let [shifted (cond
                  (zero? c-off) a-cnt
                  (pos? c-off) (int-add (int-lit c-off) a-cnt)
                  :else (int-sub a-cnt (int-lit (-' c-off))))
        tdiv (e/app* (c "Int.tdiv") shifted denom)
        lhs (int-add a-acc tdiv)
        rhs' (if (zero-int? e-acc) rhs (int-add e-acc rhs))]
    (int-eq lhs rhs')))

(defn- quot-conservation-plans
  "Synthesise quotient conservation plans (`k + Int.tdiv (i + c) d = R` with `0 ≤ i`) when the
   group's postcondition compares its result to `Int.tdiv (e_i + c0) d`."
  [nonneg-fn grp init-templates]
  (let [ctx (:ctx grp)
        k (count (:args (first init-templates)))]
    (if-let [target (and (>= k 2) (extract-vlong-eq-target (:q-body grp) (:r-id grp)))]
      (if-let [[numer denom] (const-app? target "Int.tdiv" 2)]
        (if-let [d (let [v (int-lit-val denom)] (when (and v (> v 1)) v))]
          (vec
           (for [p-cnt (range k)
                 :let [e-cnt (first-vlong-expr init-templates ctx p-cnt)]
                 :when (and e-cnt (nonneg-fn e-cnt))
                 :let [c0 (linear-offset numer e-cnt)]
                 :when (some? c0)
                 p-acc (range k)
                 :when (not= p-acc p-cnt)
                 :let [e-acc (first-vlong-expr init-templates ctx p-acc)]
                 :when e-acc
                 :let [qspec {:p-cnt p-cnt :p-acc p-acc :c0 c0 :d d
                              :denom denom :rhs target :e-acc e-acc}]]
             {:gen-from 0
              :scalar {p-cnt {:ctor "CljM.V.vlong" :type IntT :guard-fn (fn [a] [(int-le int-zero a)])}
                       p-acc {:ctor "CljM.V.vlong" :type IntT :guard-fn nil}}
              :quot-rel qspec}))
          [])
        [])
      [])))

(defn candidate-plans
  "Build ordered `{:templates :split-keys :plan}` candidates for a group that did not close
   under exact templates."
  [nonneg-fn grp init-templates res]
  (let [ctx (:ctx grp)
        entries (or (:entries res) [])
        round0 (or (:round0-new res) [])
        templates (or (:templates res) init-templates)
        split-keys (or (:split-keys res) #{})
        vprobes (merge-vlong-probes entries)
        div (or (:diverged res)
                (when-let [d (and (:calls res) (seq (fallback-div-pos templates entries)))]
                  {:gen-from 0 :div-pos d}))
        quot-plans (mapv (fn [p] {:templates init-templates :split-keys #{} :plan p})
                         (quot-conservation-plans nonneg-fn grp init-templates))
        scalar-plans (when div
                       (mapv (fn [p] {:templates templates :split-keys split-keys :plan p})
                             (scalar-gen-plans nonneg-fn ctx templates (:div-pos div) (:gen-from div) vprobes)))
        cons-plans (mapv (fn [p] {:templates init-templates :split-keys #{} :plan p})
                         (concat (pair-conservation-plans nonneg-fn ctx init-templates round0)
                                 (list-conservation-plans ctx init-templates round0)))]
    (vec (concat quot-plans scalar-plans cons-plans))))

;; ── Applying a plan to templates ────────────────────────────────────────────────────────

(defn- generalize-list-ctx [fresh-id tm {:keys [pos ctx-id elem-ty]}]
  (let [arg (nth (:args tm) pos)]
    (if (some #{ctx-id} (fvars-in arg))
      (let [lid (fresh-id)
            lty (e/app (e/const' (nm "List") [lvl/zero]) elem-ty)
            arg' (match-eqns/replace-subterm arg (e/fvar ctx-id) (e/fvar lid))]
        [(assoc (:args tm) pos arg') (conj (vec (:vars tm)) [lid (str "xs" pos) lty])])
      [(:args tm) (vec (:vars tm))])))

(defn- child-quot-c
  "Compute the shifted quotient offset `c'` for a new template reached from `from-tm` under
   `qspec` (`a_cnt' = a_cnt + d_cnt`, `a_acc' = a_acc + d_acc` => `c' = c - d_cnt - d * d_acc`)."
  [qspec tm from-tm]
  (if-let [c-parent (when from-tm (:quot-c from-tm))]
    (let [d-cnt (int-delta (nth (:args tm) (:p-cnt qspec)))
          d-acc (int-delta (nth (:args tm) (:p-acc qspec)))]
      (if (and (some? d-cnt) (some? d-acc))
        (-' c-parent d-cnt (*' (:d qspec) d-acc))
        (:c0 qspec)))
    (:c0 qspec)))

(defn generalize-template
  "Generalise template `tm` according to `plan` using `fresh-id` for new template variables.
   Optional `from-tm` carries the parent template's `:quot-c` offset for quotient plans."
  ([fresh-id tm plan] (generalize-template fresh-id tm plan nil))
  ([fresh-id tm {:keys [scalar list-ctx rel-guard-fn quot-rel]} from-tm]
   (let [[args vars] (if list-ctx
                       (generalize-list-ctx fresh-id tm list-ctx)
                       [(:args tm) (vec (:vars tm))])
         [args vars guards]
         (reduce (fn [[args vars guards] [pos {val-type :type :keys [ctor guard-fn]}]]
                   (let [arg (nth args pos)]
                     (if (const-app? arg ctor 1)
                       (let [vid (fresh-id)
                             vexpr (e/fvar vid)]
                         [(assoc args pos (e/app (c ctor) vexpr))
                          (conj vars [vid (str "acc" pos) val-type])
                          (if guard-fn (into guards (guard-fn vexpr)) guards)])
                       [args vars guards])))
                 [args vars (vec (:guards tm))]
                 scalar)
         used (set (mapcat fvars-in args))
         tm' {:vars (filterv (fn [[id]] (used id)) vars) :args args :guards guards}
         tm' (if rel-guard-fn (update tm' :guards into (rel-guard-fn tm')) tm')]
     (if quot-rel
       (let [c-off (child-quot-c quot-rel tm from-tm)
             [a-cnt] (const-app? (nth (:args tm') (:p-cnt quot-rel)) "CljM.V.vlong" 1)
             [a-acc] (const-app? (nth (:args tm') (:p-acc quot-rel)) "CljM.V.vlong" 1)]
         (if (and a-cnt a-acc)
           (-> tm'
               (update :guards conj (quot-guard-expr quot-rel a-cnt a-acc c-off))
               (assoc :quot-c c-off))
           tm'))
       tm'))))

(defn apply-plan-to-templates
  "Apply `plan` to `templates`, deduplicating by `template-key`."
  [fresh-id templates {:keys [keep-init? gen-from] :as plan}]
  (if keep-init?
    (vec templates)
    (distinct-templates (map-indexed (fn [i tm] (if (>= i (or gen-from 0)) (generalize-template fresh-id tm plan) tm))
                                     templates))))
