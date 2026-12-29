(ns writ.lean.clj-model.total-deep
  "Lazy top-down walking for deep conformance models in `clj_model_total` (issue #224).

   A wide closed-record state (like Tendermint's 10-field `State`, ~120 conjuncts in its
   shape test) translates `(and c1 ... c120)` into a 500+ deep AST that exceeds simp's
   `maxRecDepth = 512` before `clj_model_total` even runs. Walking the model lazily from the
   top avoids both deep simp recursion and expanding untouched fields of the state:
   - non-recursive user model defs (`*.clj`, `clj.*`) unfold lazily one head step at a time;
   - map/record/collection ops reduce by capped lazy WHNF (`whnf-op`) so `get`/`assoc`/
     `contains?`/`count` on a 10-field record never touch the other 9 fields;
   - `(if test true (throw ...))` enters `:answer` mode (`CljM.ans_check_truthy`), where
     `(and c1 c2)` splits linearly (`CljM.ans_and_truthy`) with O(1) depth;
   - `every?` over chains, literal sets, `encListC` and `conj`ed sets decomposes structurally
     (`CljM.ans_every_truthy`, `CljM.mapTruthy_*`) without splitting on `CljM.ord` or
     expanding `dedupBy`, caching closed element proofs across sets;
   - `conj` onto a `vset` rewrites via `CljM.conj1_vset_some` without splitting the rest of
     the state;
   - a lookup/op stuck on a finite-type atom (e.g. a `Prod.fst` projection of a round) splits
     on that atom's recursor (`W.rec`), specializing dependent hypotheses into each branch."
  (:require [clojure.string :as str]
            [writ.kernel.expr :as k]
            [writ.kernel.tc :as ktc]
            [writ.lean.clj-model.finite :as fin]
            [writ.lean.clj-model.total-terms :refer [const one bool-ty btrue bfalse V vnil head-name args eqb refl option beta mentions-term? strip-names]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta :as meta]
            [writ.lean.name :as name]
            [writ.lean.reduce :as r]
            [writ.lean.tactic.proof :as tp]))

(def ^:dynamic *closed-proofs*
  "Atom of `{closed-type -> closed-proof}` cached within one `clj_model_total` run."
  nil)

(def ^:dynamic *proved*
  "Atom of `{goal-type -> [proof required-lctx]}` cached within one `clj_model_total` run
   for coarse subgoals (conjuncts, `every?`, `memC`) so sibling case branches reuse proofs
   of unchanged subgoals without re-proving them."
  nil)

(defn- fvar-ids-of
  "Set of free variable IDs occurring in `x` (DAG-safe via IdentityHashMap)."
  [x]
  (let [seen (java.util.IdentityHashMap.)
        out (volatile! #{})]
    (letfn [(go [y]
              (when (and y (e/has-fvar-flag y) (nil? (.get seen y)))
                (.put seen y Boolean/TRUE)
                (case (e/tag y)
                  :fvar (vswap! out conj (e/fvar-id y))
                  :app (do (go (e/app-fn y)) (go (e/app-arg y)))
                  :lam (do (go (e/lam-type y)) (go (e/lam-body y)))
                  :forall (do (go (e/forall-type y)) (go (e/forall-body y)))
                  :let (do (go (e/let-type y)) (go (e/let-value y)) (go (e/let-body y)))
                  :mdata (go (e/mdata-expr y))
                  :proj (go (e/proj-struct y))
                  nil)))]
      (go x))
    @out))

(defn- required-lctx
  "Transitive closure of local declarations in `lctx` referenced by `ty` and `pf` (walking each
   referenced declaration's `:type` and `:value`/`:val`). Returns `{id decl}` when every
   referenced fvar is present in `lctx`, or nil if any referenced fvar is missing/unresolved."
  [lctx ty pf]
  (loop [todo (into (fvar-ids-of ty) (fvar-ids-of pf))
         reqs {}]
    (if (empty? todo)
      reqs
      (let [id (first todo)
            more (disj todo id)]
        (if (contains? reqs id)
          (recur more reqs)
          (when-let [d (get lctx id)]
            (let [deps (cond-> #{}
                         (:type d) (into (fvar-ids-of (:type d)))
                         (:value d) (into (fvar-ids-of (:value d)))
                         (:val d) (into (fvar-ids-of (:val d))))]
              (recur (into more (remove reqs deps))
                     (assoc reqs id d)))))))))

(defn cached-goal-proof
  "Look up a previously proved subgoal of type `ty` in `*proved*` whose goal and proof's
   transitive free-variable declarations all exist in `lctx` identically; return `pf` or nil."
  [lctx ty]
  (when (and *proved* (not (e/has-mvar? ty)))
    (when-let [[pf reqs] (get @*proved* ty)]
      (when-let [cur (required-lctx lctx ty pf)]
        (when (= reqs cur)
          pf)))))

(defn- cache-proved!
  "Record the completed proof of metavariable `gid` (type `ty`, context `lctx`) in `*proved*`
   when every free variable transitively referenced by `ty` and the zonked proof is resolved
   in `lctx`."
  [ps gid lctx ty]
  (when (and ps *proved* (not (e/has-mvar? ty)) (not (contains? @*proved* ty)))
    (let [pf (meta/zonk-expr (:meta-mctx ps) (e/mvar gid))]
      (when (and pf (not (e/has-mvar? pf)))
        (when-let [reqs (required-lctx lctx ty pf)]
          (swap! *proved* assoc ty [pf reqs])))))
  ps)

(def ^:private whnf-hb 12000)

(defn- get-tc [env lctx]
  (if (some (fn [[_ d]] (some? (:value d))) lctx)
    (let [tc (ktc/mk-tc env)]
      (doseq [[id d] lctx :when (some? (:value d))]
        (vswap! (:lctx tc) assoc id d))
      tc)
    (if-let [c *closed-proofs*]
      (or (::tc @c) (let [tc (ktc/mk-tc env)] (swap! c assoc ::tc tc) tc))
      (ktc/mk-tc env))))

(defn- kwhnf
  "Kernel WHNF of `t` with heartbeat cap `cap` (~30x faster than meta-layer `r/whnf`, and
   caches reductions across the tactic run)."
  [capped {:keys [env lctx t cap]}]
  (let [tc (get-tc env lctx)]
    (capped (or cap whnf-hb) #(ktc/whnf tc t))))

(def ^:private direct-whnf-ops
  "Single-step structural model ops whose WHNF is kept only when it reaches a constructor/value/if.
   Excludes non-monadic structural recursions (`entriesC`, `valsC`, `keysC`) whose kernel WHNF
   leaks `V.below` `PProd.mk` in the tail; those are stepped syntactically in `unfold-chain-head`."
  #{"CljM.get" "CljM.get3" "CljM.assoc" "CljM.dissoc" "CljM.containsQ"
    "CljM.mapQ" "CljM.setQ" "CljM.someQ" "CljM.nilQ" "CljM.not"
    "CljM.intQ" "CljM.integerQ" "CljM.stringQ" "CljM.keywordQ" "CljM.booleanQ"
    "CljM.vectorQ" "CljM.listQ" "CljM.seqQ" "CljM.collQ" "CljM.mapEntryQ"
    "CljM.nth" "CljM.nth3" "CljM.key" "CljM.val"
    "CljM.count" "CljM.vals" "CljM.keys" "CljM.elems" "CljM.oelems" "CljM.selems"
    "CljM.truthy" "CljM.clen" "CljM.isNil"
    "CljM.first" "CljM.rest" "CljM.next" "CljM.second" "CljM.emptyQ" "CljM.seq" "CljM.cons"})

(def ^:private closed-whnf-ops
  "Comparison/arithmetic/set ops reduced by WHNF only when closed (free Ints stay on `simp-e`
   so `CljM.Int_lt`/`CljM.inLong` spellings are preserved for omega)."
  #{"CljM.eq" "CljM.neq" "CljM.lt" "CljM.le" "CljM.gt" "CljM.ge"
    "CljM.add" "CljM.sub" "CljM.inc" "CljM.dec" "CljM.conj1"})

(def ^:private bind-whnf-ops
  "Multi-step model ops whose WHNF may also yield `Option.bind`."
  #{"CljM.getIn" "CljM.getInC" "CljM.getIn3" "CljM.assocIn" "CljM.assocInC"
    "CljM.updateIn" "CljM.updateInC" "CljM.invoke" "CljM.invoke3"
    "CljM.has" "CljM.findE" "CljM.findV" "CljM.selectKeys"
    "CljM.set" "CljM.memSet" "CljM.filter" "CljM.map" "CljM.some" "CljM.into" "CljM.conjC"})

(def ^:private clean-heads
  #{"Option.some" "Option.none" "Bool.true" "Bool.false" "Bool.rec" "ite"})

(defn- clean-result? [allow-bind? x]
  (let [h (head-name x)]
    (or (clean-heads h)
        (and allow-bind? (= "Option.bind" h))
        (and h (str/starts-with? h "CljM.V.v")))))

(defn- goal [ps gid] (tp/current-goal (assoc ps :goals [gid])))

(defn- closed? [x]
  (and (not (e/has-fvar-flag x)) (not (e/has-mvar? x))))

(defn- closed-val
  "Reduce closed term `x` to its constructor name using the shared cached kernel `tc`."
  ([capped env x] (closed-val capped env x 3000))
  ([capped env x cap]
   (when (closed? x)
     (when-let [w (kwhnf capped {:env env :lctx (r/empty-lctx) :t x :cap cap})]
       (when (e/const? w) (head-name w))))))

(defn model-def?
  "Is `hn` a non-recursive user model definition (`*.clj` or `clj.*`)?"
  [env hn]
  (when (and hn (or (str/ends-with? hn ".clj") (str/starts-with? hn "clj.")))
    (let [n (name/from-string hn)
          ci (env/lookup env n)]
      (boolean (and ci (env/def? ci) (nil? (env/lookup env (name/from-string (str hn "._sunfold")))))))))

(defn unfold-model-head
  "Unfold a non-recursive user model definition at the head of `t` once (beta-reducing its
   arguments without touching the body); nil otherwise."
  [ps gid t]
  (let [env (:env ps)
        hn (head-name t)]
    (when (model-def? env hn)
      (r/unfold-head-once env t (:lctx (goal ps gid)) nil))))

(defn- unwrap-some-getD
  "Definitionally simplify `Option.some (Option.getD _ (Option.some _ x) _)` -> `Option.some x`
   (and `Option.getD _ (Option.some _ x) _ -> x`), keeping map/record lookups clean."
  [x]
  (letfn [(peel [v]
            (if (and (= "Option.getD" (head-name v))
                     (= "Option.some" (head-name (second (args v)))))
              (recur (last (args (second (args v)))))
              v))]
    (if (= "Option.some" (head-name x))
      (let [[α v] (args x)
            v' (peel v)]
        (if (identical? v v') x (e/app* (e/get-app-fn x) α v')))
      (peel x))))

(defn whnf-op
  "Capped lazy kernel WHNF of a model op `t`, returning the reduced term only when it reaches
   a clean walkable head (never leaking a stuck `keq` bind from a single-step map lookup)."
  [{:keys [capped]} ps gid t]
  (let [hn (head-name t)
        direct? (or (direct-whnf-ops hn) (and (closed-whnf-ops hn) (closed? t)))
        bind? (bind-whnf-ops hn)]
    (when (or direct? bind?)
      (let [lctx (:lctx (goal ps gid))
            t2 (kwhnf capped {:env (:env ps) :lctx lctx :t t})]
        (when (and t2 (not= t2 t) (clean-result? bind? t2))
          (unwrap-some-getD t2))))))

(defn- answer-goal [o]
  (eqb (e/app (const "CljM.truthy") (e/app* (const "Option.getD" [lvl/zero]) V o vnil)) btrue))

;; ── Law guard `(if test true (throw ...))` and `(and c1 c2)` ────────────────────────────

(defn- guard-body-match
  "Match `Option.bind test (fun r => Bool.rec _ none (some v) (CljM.truthy r))`, returning
   `[test v]` when `v` does not depend on `r`."
  [m]
  (when (= "Option.bind" (head-name m))
    (let [[α β test f] (args m)]
      (when (and (= V α) (= V β) (e/lam? f))
        (let [body (e/lam-body f)]
          (when (and (= "Bool.rec" (head-name body)) (= 4 (count (args body))))
            (let [[_ a b c] (args body)]
              (when (and (= "Option.none" (head-name a))
                         (= "Option.some" (head-name b))
                         (= "CljM.truthy" (head-name c))
                         (= (e/bvar 0) (first (args c))))
                (let [v (last (args b))]
                  (when-not (e/has-loose-bvars? v)
                    [test v]))))))))))

(defn by-check-truthy
  "Enter `:answer` mode from a law's `(if test true (throw ...))` guard (with or without an
   outer decoder `k` like `CljM.decBool`). Returns updated `ps` or nil."
  [{:keys [by capped]} ps gid {:keys [P β t]}]
  (when (= "Option.bind" (head-name t))
    (let [[α _ m k] (args t)]
      (or (when-let [[test v] (and (= V α) (guard-body-match (beta m)))]
            (let [kv (e/app P (e/app k v))]
              (when (= "Bool.true" (closed-val capped (:env ps) kv whnf-hb))
                (by ps gid "CljM.ans_check_truthy" [β P test v k (refl btrue)] [(answer-goal test)]))))
          (when-let [[test v] (guard-body-match t)]
            (let [sv (e/app P (e/app* (const "Option.some" [lvl/zero]) V v))]
              (when (= "Bool.true" (closed-val capped (:env ps) sv whnf-hb))
                (by ps gid "CljM.ans_guard_truthy" [P test v (refl btrue)] [(answer-goal test)]))))))))

(defn- and-truthy-match
  "Match `(and c1 c2)` as `Option.bind c1 (fun t => Bool.rec _ (some t) c2 (truthy t))`."
  [t]
  (when (= "Option.bind" (head-name t))
    (let [[α β c1 f] (args t)]
      (when (and (= V α) (= V β) (e/lam? f))
        (let [body (e/lam-body f)]
          (when (and (= "Bool.rec" (head-name body)) (= 4 (count (args body))))
            (let [[_ a c2 c] (args body)]
              (when (and (= "Option.some" (head-name a))
                         (= (e/bvar 0) (last (args a)))
                         (= "CljM.truthy" (head-name c))
                         (= (e/bvar 0) (first (args c)))
                         (not (e/has-loose-bvars? c2)))
                [c1 c2]))))))))

(defn by-bind-and-true
  "When `Option.bind (and c1 c2) k` has an unconditionally truthy `c1` (such as a precondition
   shape-test conjunct), discharge `c1` without splitting (`CljM.ans_bind_and_true`) and move
   directly to `Option.bind c2 k`."
  [{:keys [step! new-goal close prove-no-split prove attempt]} ps gid {:keys [β P mk t]}]
  (when (= "Option.bind" (head-name t))
    (let [[α _ m k] (args t)
          m (beta m)]
      (when (= V α)
        (when-let [[c1 c2] (and-truthy-match m)]
          (attempt
           #(let [[ps h1] (new-goal ps gid (answer-goal c1))
                  ps (prove-no-split ps h1)]
              (step!)
              (let [bind (e/get-app-fn t)
                    t2 (e/app* bind V β c2 k)
                    [ps h2] (new-goal ps gid (mk t2))
                    ps (close ps gid (e/app* (const "CljM.ans_bind_and_true") β P c1 c2 k (e/mvar h1) (e/mvar h2)))]
                (prove ps h2)))))))))

(defn- or-truthy-match
  "Match `(or c1 c2)` as `Option.bind c1 (fun t => Bool.rec _ c2 (Option.some t) (CljM.truthy t))`."
  [t]
  (when (= "Option.bind" (head-name t))
    (let [[α β c1 f] (args t)]
      (when (and (= V α) (= V β) (e/lam? f))
        (let [body (e/lam-body f)]
          (when (and (= "Bool.rec" (head-name body)) (= 4 (count (args body))))
            (let [[_ c2 b c] (args body)]
              (when (and (= "Option.some" (head-name b))
                         (= (e/bvar 0) (last (args b)))
                         (= "CljM.truthy" (head-name c))
                         (= (e/bvar 0) (first (args c)))
                         (not (e/has-loose-bvars? c2)))
                [c1 c2]))))))))

(defn- reduce-or-gets
  "Definitionally reduce `CljM.get`/`CljM.getIn` binds inside an `(or ...)` chain so a
   disjunction over a closed-record field `(or (= l0 (get (get s :f) k)) ...)` sheds the
   surrounding record `s` (and its `List` fields) in one step, letting `fin/goal-proof` or
   `closed-bool-proof` close the entire `or` without splitting."
  [capped env lctx t]
  (let [cache (atom {})
        eval-m (fn [m]
                 (if-let [hit (find @cache m)]
                   (val hit)
                   (let [r (when (#{"CljM.get" "CljM.get3" "CljM.getIn" "CljM.getInC"} (head-name m))
                             (let [w (kwhnf capped {:env env :lctx lctx :t m})]
                               (when (and w (= "Option.some" (head-name w)))
                                 (unwrap-some-getD (last (args w))))))]
                     (swap! cache assoc m r)
                     r)))]
    (letfn [(red-branch [x]
              (let [x (beta x)]
                (if (= "Option.bind" (head-name x))
                  (let [[α β m f] (args x)
                        m (beta m)]
                    (cond
                      (= "Option.bind" (head-name m))
                      (let [[_ _ m0 g0] (args m)]
                        (if-let [v (eval-m (beta m0))]
                          (red-branch (e/app* (e/get-app-fn x) α β (beta (e/app g0 v)) f))
                          x))
                      (= "Option.some" (head-name m))
                      (red-branch (beta (e/app f (last (args m)))))
                      :else
                      (if-let [v (eval-m m)]
                        (red-branch (beta (e/app f v)))
                        x)))
                  x)))
            (go [x]
              (if-let [[c1 c2] (or-truthy-match x)]
                (let [[α β _ f] (args x)
                      c1' (red-branch c1)
                      c2' (go c2)]
                  (if (and (= c1' c1) (= c2' c2))
                    x
                    (let [body (e/lam-body f)
                          [mot _ b cond-e] (args body)
                          f' (e/lam (e/lam-name f) (e/lam-type f)
                                    (e/app* (e/get-app-fn body) mot c2' b cond-e) (e/lam-info f))]
                      (e/app* (e/get-app-fn x) α β c1' f'))))
                (red-branch x)))]
      (go t))))

(defn by-or-reduce
  "In `:answer` mode on `(or c1 c2)`, definitionally reduce record lookups across all branches
   of the `or`-chain so `fin/goal-proof` / `closed-bool-proof` can close it in one step."
  [{:keys [capped reduce-to]} ps gid {:keys [kind mk t]}]
  (when (and (= :answer kind) (or-truthy-match t))
    (let [lctx (:lctx (goal ps gid))
          t2 (reduce-or-gets capped (:env ps) lctx t)]
      (when (and t2 (not= t2 t))
        (reduce-to ps gid (mk t2))))))

(defn by-and-truthy
  "Split `(and c1 c2)` in `:answer` mode into independent subgoals for `c1` and `c2`
   (`CljM.ans_and_truthy`), keeping O(N) linear work with no exponential backtracking."
  [{:keys [step! new-goal close prove]} ps gid {:keys [kind t]}]
  (when (= :answer kind)
    (when-let [[c1 c2] (and-truthy-match t)]
      (step!)
      (let [lctx (:lctx (goal ps gid))
            g1-ty (answer-goal c1)
            g2-ty (answer-goal c2)
            [ps h1] (new-goal ps gid g1-ty)
            ps (cache-proved! (prove ps h1) h1 lctx g1-ty)
            [ps h2] (new-goal ps gid g2-ty)
            ps (close ps gid (e/app* (const "CljM.ans_and_truthy") c1 c2 (e/mvar h1) (e/mvar h2)))]
        (prove ps h2)))))

;; ── Closed proof cache (shared across identical set/element checks) ─────────────────────

(defn- prove-forall-closed
  "Prove closed `ty` (`∀ x : α, ...` or plain `Eq Bool ... true`) in an empty local context
   and cache the resulting closed proof term in `*closed-proofs*` keyed up to alpha-equivalence.
   Returns `[ps proof]`."
  [{:keys [run prove-split]} ps ty]
  (let [ck (when (and *closed-proofs* (closed? ty)) (strip-names ty))]
    (if-let [hit (when ck (get @*closed-proofs* ck))]
      [ps hit]
      (let [[ps id] (tp/fresh-mvar ps ty (r/empty-lctx))
            ps (if (e/forall? ty)
                 (let [[ps [g]] (run ps id '(intro x))]
                   (prove-split ps g))
                 (prove-split ps id))
            pf (meta/zonk-expr (:meta-mctx ps) (e/mvar id))]
        (when (and ck (closed? pf))
          (swap! *closed-proofs* assoc ck pf))
        [ps pf]))))

;; ── Structural `every?` (`CljM.mapTruthy`) ──────────────────────────────────────────────

(defn- map-truthy-ty [f it]
  (eqb (e/app* (const "CljM.mapTruthy") f it) btrue))

(defn- step-entry-chain
  "Step `CljM.entriesC`/`CljM.valsC`/`CljM.keysC` on a `ventry`/`vnil` syntactically
   (definitionally equal by `rfl`, keeping clean recursive tails instead of `V.below` `PProd.mk`)."
  [hn e]
  (let [e (beta e)]
    (case (head-name e)
      "CljM.V.vnil" vnil
      "CljM.V.ventry"
      (let [[k w r] (args e)
            item (case hn
                   "CljM.entriesC" (e/app* (const "CljM.V.vment") k w)
                   "CljM.valsC" w
                   "CljM.keysC" k)]
        (e/app* (const "CljM.V.vcons") item (e/app (const hn) r)))
      nil)))

(defn- unfold-chain-head
  "Unfold a `wenc_*` or step a chain helper (`valsC`, `keysC`, `entriesC`, `items`) cleanly
   without ever exposing `V.below` `PProd.mk`."
  [{:keys [capped]} ps gid it]
  (let [hn (head-name it)
        lctx (:lctx (goal ps gid))
        clean-chain? #{"CljM.V.vcons" "CljM.V.vnil" "CljM.encListC" "CljM.lchain" "CljM.appendC" "Bool.rec"}]
    (cond
      (and hn (str/starts-with? hn "CljM.wenc_"))
      (r/unfold-head-once (:env ps) it lctx nil)
      (#{"CljM.valsC" "CljM.keysC" "CljM.entriesC"} hn)
      (let [[e] (args it)]
        (or (step-entry-chain hn e)
            (let [e2 (kwhnf capped {:env (:env ps) :lctx lctx :t e})]
              (when (and e2 (not= e2 e))
                (step-entry-chain hn e2)))))
      (= "CljM.items" hn)
      (let [it2 (kwhnf capped {:env (:env ps) :lctx lctx :t it})]
        (when (and it2 (not= it2 it) (clean-chain? (head-name it2))) it2)))))

(defn- prove-forall-elem
  "Prove `∀ x : α, body[x]` for `gid`, using the closed proof cache when closed."
  [{:keys [new-goal run prove] :as ops} ps gid {:keys [α body]}]
  (let [ty (e/forall' "x" α body :default)]
    (if (closed? ty)
      (let [[ps pf] (prove-forall-closed ops ps ty)]
        [ps pf])
      (let [[ps h] (new-goal ps gid ty)
            [ps [g]] (run ps h '(intro x))
            ps (prove ps g)]
        [ps (e/mvar h)]))))

(defn- prove-chain-struct
  "Shared structural recursion over chain `it` for `prove-map-truthy` and `prove-isSome-memC`.
   `spec` supplies `:arg`, `:it`, `:goal-ty`, `:elem-ty`, `:forall-body`, and `:lemmas`
   (`{:vnil :vcons :appendC :bool-rec :encListC :lchain-map}`). Guards recursive subproofs
   with `when-let` so a failed left branch returning `nil` never propagates into `new-goal`."
  [{:keys [step! new-goal close prove] :as ops} ps gid
   {:keys [arg it goal-ty elem-ty forall-body lemmas] :as spec}]
  (step!)
  (let [it (beta it)
        hn (head-name it)
        recur-it (fn [ps' gid' it']
                   (prove-chain-struct ops ps' gid' (assoc spec :it it')))]
    (case hn
      "CljM.V.vnil"
      (close ps gid (e/app (const (:vnil lemmas)) arg))

      "CljM.V.vcons"
      (let [[h t] (args it)
            lctx (:lctx (goal ps gid))
            ety (elem-ty h)
            [ps hh] (new-goal ps gid ety)
            [ps ht] (new-goal ps gid (goal-ty t))
            ps (close ps gid (e/app* (const (:vcons lemmas)) arg h t (e/mvar hh) (e/mvar ht)))]
        (when-let [ps (prove ps hh)]
          (recur-it (cache-proved! ps hh lctx ety) ht t)))

      "CljM.appendC"
      (let [[a b] (args it)
            [ps ha] (new-goal ps gid (goal-ty a))
            [ps hb] (new-goal ps gid (goal-ty b))
            ps (close ps gid (e/app* (const (:appendC lemmas)) arg a b (e/mvar ha) (e/mvar hb)))]
        (when-let [ps (recur-it ps ha a)]
          (recur-it ps hb b)))

      "Bool.rec"
      (let [[_ a b c] (args it)
            [ps ha] (new-goal ps gid (goal-ty a))
            [ps hb] (new-goal ps gid (goal-ty b))
            ps (close ps gid (e/app* (const (:bool-rec lemmas)) arg a b c (e/mvar ha) (e/mvar hb)))]
        (when-let [ps (recur-it ps ha a)]
          (recur-it ps hb b)))

      "CljM.encListC"
      (let [[α e-fn xs] (args it)
            [ps pf] (prove-forall-elem ops ps gid {:α α :body (forall-body e-fn)})]
        (close ps gid (e/app* (const (:encListC lemmas)) α e-fn arg xs pf)))

      "CljM.lchain"
      (when-let [lem (:lchain-map lemmas)]
        (let [[lst] (args it)]
          (when (= "List.map" (head-name lst))
            (let [[α _ e-fn xs] (args lst)]
              ;; Never drop range/set/append element bounds: `total.clj`'s `CljM.allL` /
              ;; `prove-all` handles `CljM.rangeL`, `List.set`, `HAppend.hAppend` precisely.
              (when-not (#{"CljM.rangeL" "List.set" "HAppend.hAppend"} (head-name xs))
                (let [[ps pf] (prove-forall-elem ops ps gid {:α α :body (forall-body e-fn)})]
                  (close ps gid (e/app* (const lem) α e-fn arg xs pf))))))))

      (when-let [it2 (unfold-chain-head ops ps gid it)]
        (let [[ps id] (new-goal ps gid (goal-ty it2))]
          (recur-it (close ps gid (e/mvar id)) id it2))))))

(def ^:private map-truthy-lemmas
  {:vnil "CljM.mapTruthy_vnil"
   :vcons "CljM.mapTruthy_vcons"
   :appendC "CljM.mapTruthy_appendC"
   :bool-rec "CljM.mapTruthy_bool_rec"
   :encListC "CljM.mapTruthy_encListC"
   :lchain-map "CljM.mapTruthy_lchain_map"})

(defn prove-map-truthy
  "Prove `gid : CljM.mapTruthy f it = true` by `it`'s structure (never splitting on `ord` or
   expanding `dedupBy`). Returns updated `ps` or nil."
  [ops ps gid {:keys [f it]}]
  (prove-chain-struct ops ps gid
                      {:arg f
                       :it it
                       :goal-ty #(map-truthy-ty f %)
                       :elem-ty #(answer-goal (beta (e/app f %)))
                       :forall-body #(answer-goal (e/app f (e/app % (e/bvar 0))))
                       :lemmas map-truthy-lemmas}))

(defn- elems-of
  "Return `it` when `CljM.elems v` reduces cleanly to `Option.some it`; else nil."
  [{:keys [capped]} ps gid v]
  (let [v (beta v)
        lctx (:lctx (goal ps gid))
        v (if (some-> (head-name v) (str/starts-with? "CljM.wenc_"))
            (or (r/unfold-head-once (:env ps) v lctx nil) v)
            v)]
    (case (head-name v)
      ("CljM.V.vset" "CljM.V.vvec" "CljM.V.vlist") (first (args v))
      "CljM.V.vlseq" (second (args v))
      ("CljM.V.vmap" "CljM.V.vumap") (e/app (const "CljM.entriesC") (first (args v)))
      "CljM.V.vnil" vnil
      (let [el (e/app (const "CljM.elems") v)
            r (kwhnf capped {:env (:env ps) :lctx lctx :t el})]
        (when (and r (= "Option.some" (head-name r)))
          (last (args r)))))))

(def ^:private all-truthy-k
  (e/app* (const "Option.some" [lvl/zero]) V
          (e/app (const "CljM.V.vbool") (e/app (const "CljM.allTruthy") (e/bvar 0)))))

(defn- map-truthy-bind-match
  "Match `Option.bind (CljM.mapC f it) (fun rs => Option.some (CljM.V.vbool (CljM.allTruthy rs)))`."
  [t]
  (when (= "Option.bind" (head-name t))
    (let [[_ _ m k] (args t)
          m (beta m)]
      (when (and (= "CljM.mapC" (head-name m)) (e/lam? k) (= V (e/lam-type k)) (= all-truthy-k (e/lam-body k)))
        (args m)))))

(defn- prove-or-cached-map-truthy [ops ps {:keys [hm lctx f it]}]
  (let [mty (map-truthy-ty f it)]
    (if-let [pf (cached-goal-proof lctx mty)]
      ((:close ops) ps hm pf)
      (when-let [ps (prove-map-truthy ops ps hm {:f f :it it})]
        (cache-proved! ps hm lctx mty)))))

(defn by-every-truthy
  "Prove `CljM.every f v` or `Option.bind (CljM.mapC f it) (fun rs => some (vbool (allTruthy rs)))`
   in `:answer` mode via `CljM.ans_every_truthy` / `CljM.mapTruthy` + `prove-map-truthy`.
   Wrapped in `attempt` so any non-budget tactic failure falls back cleanly to `total.clj`'s
   standard `CljM.every` / `CljM.allL` path. Returns updated `ps` or nil."
  [{:keys [step! new-goal close attempt] :as ops} ps gid {:keys [kind t]}]
  (when (= :answer kind)
    (let [lctx (:lctx (goal ps gid))]
      (cond
        (= "CljM.every" (head-name t))
        (let [[f v] (args t)]
          (when-let [it (elems-of ops ps gid v)]
            (attempt
             #(do (step!)
                  (let [he (e/app* (const "Eq.refl" [one]) (option V) (e/app* (const "Option.some" [lvl/zero]) V it))
                        [ps hm] (new-goal ps gid (map-truthy-ty f it))
                        ps (close ps gid (e/app* (const "CljM.ans_every_truthy") f v it he (e/mvar hm)))]
                    (prove-or-cached-map-truthy ops ps {:hm hm :lctx lctx :f f :it it}))))))

        :else
        (when-let [[f it] (map-truthy-bind-match t)]
          (attempt
           #(do (step!)
                (let [[ps hm] (new-goal ps gid (map-truthy-ty f it))
                      ps (close ps gid (e/mvar hm))]
                  (prove-or-cached-map-truthy ops ps {:hm hm :lctx lctx :f f :it it})))))))))

(defn step-chain-op
  "Step `CljM.mapC f it` or `CljM.everyC f it` lazily one element when `it` is `vnil` or `vcons`
   (or reduces to one via `unfold-chain-head`), avoiding monolithic `simp-e` over the whole chain."
  [ops ps gid m]
  (let [hn (head-name m)]
    (when (#{"CljM.mapC" "CljM.everyC"} hn)
      (let [[f it] (args m)
            it (beta it)
            ih (head-name it)
            it (if (or (= "CljM.V.vnil" ih) (= "CljM.V.vcons" ih))
                 it
                 (or (unfold-chain-head ops ps gid it) it))
            ih (head-name it)
            bind (const "Option.bind" [lvl/zero lvl/zero])]
        (case [hn ih]
          ["CljM.mapC" "CljM.V.vnil"] (e/app* (const "Option.some" [lvl/zero]) V vnil)
          ["CljM.mapC" "CljM.V.vcons"]
          (let [[h t] (args it)]
            (e/app* bind V V (beta (e/app f h))
                    (e/lam "y" V
                           (e/app* bind V V (e/app* (const "CljM.mapC") f t)
                                   (e/lam "r" V (e/app* (const "Option.some" [lvl/zero]) V
                                                        (e/app* (const "CljM.V.vcons") (e/bvar 1) (e/bvar 0)))
                                          :default))
                           :default)))
          ["CljM.everyC" "CljM.V.vnil"] (e/app* (const "Option.some" [lvl/zero]) V (e/app (const "CljM.V.vbool") btrue))
          ["CljM.everyC" "CljM.V.vcons"]
          (let [[h t] (args it)]
            (e/app* bind V V (beta (e/app f h))
                    (e/lam "y" V
                           (e/app* (const "Bool.rec" [one]) (e/lam "_" bool-ty (option V) :default)
                                   (e/app* (const "Option.some" [lvl/zero]) V (e/app (const "CljM.V.vbool") bfalse))
                                   (e/app* (const "CljM.everyC") f t)
                                   (e/app (const "CljM.truthy") (e/bvar 0)))
                           :default)))
          nil)))))

(defn keyed-eq-op?
  "Is `m` an equality op on a literal-choice `CljM.wenc_*` value where `keyed` simp lemmas
   reduce it in one step (much cleaner than `finite-bind` wrapping it in `Option.getD`)?"
  [m]
  (when (#{"CljM.eq" "CljM.neq" "CljM.keq"} (head-name m))
    (boolean (some #(some-> (head-name %) (str/starts-with? "CljM.wenc_")) (args m)))))

(defn- pure-choice-branch?
  "Is `x` a pure value choice (`Option.some _` or nested `Bool.rec` of them, as `laws/choice-cases`
   produces), with no unflattened `Option.bind` inside?"
  [x]
  (case (head-name x)
    "Option.some" true
    "Bool.rec" (let [[_ a b _] (args x)] (and (pure-choice-branch? a) (pure-choice-branch? b)))
    false))

(defn allow-finite-bind?
  "Should `finite-bind` run on `m`? Never on an unflattened `Option.bind` or a `Bool.rec`
   containing binds (which would wrap whole unreduced terms in `Option.getD`, causing huge
   `simp at hc` / `simp_all` blowups); yes on leaf ops and pure `Option.some` choice trees."
  [m]
  (case (head-name m)
    ("Option.some" "Option.none" "Option.bind") false
    "Bool.rec" (pure-choice-branch? m)
    true))

(defn- pure-finite-bool? [x]
  (let [hn (head-name x)]
    (cond
      (#{"Bool.true" "Bool.false"} hn) true
      (= "Bool.not" hn) (pure-finite-bool? (first (args x)))
      (#{"Bool.and" "Bool.or"} hn) (every? pure-finite-bool? (args x))
      (and hn (str/starts-with? hn "CljM.wenc_") (str/ends-with? hn "_eq")) true
      :else false)))

(defn simple-hyp?
  "Is hypothesis type `ty` already a simplified finite-atom Boolean expression (or a raw
   `ans_and_truthy_ctx` answer hypothesis), where running `simp [clj_model] at hc` is wasted?"
  [ty]
  (when (= "Eq" (head-name ty))
    (let [[α l r] (args ty)]
      (when (and (= bool-ty α) (#{"Bool.true" "Bool.false"} (head-name r)))
        (or (pure-finite-bool? l)
            (and (= "CljM.truthy" (head-name l))
                 (= "Option.getD" (head-name (first (args l))))))))))

(defn finite-key-lookup?
  "Is `m` a map lookup/update whose key contains a finite-type atom (`<= 8` constructors),
   better cased via `W.rec` before `finite-bind` wraps it in `Option.getD`? Excludes
   `CljM.containsQ` so set-membership preconditions (like `t/validity?` over 3 decisions)
   are handled by `finite-bind` without a 27x Cartesian case split."
  [env lctx m]
  (when (#{"CljM.get" "CljM.get3" "CljM.assoc" "CljM.dissoc" "CljM.findE"} (head-name m))
    (let [as (args m)]
      (boolean (and (>= (count as) 2)
                    (some #(<= (count (second %)) 8) (fin/atoms env lctx (nth as 1))))))))

;; ── `conj` onto a `vset` (`CljM.conj1_vset_some`) ───────────────────────────────────────

(defn- isSome-memC-ty [x it]
  (eqb (e/app* (const "Option.isSome" [lvl/zero]) bool-ty (e/app* (const "CljM.memC") x it)) btrue))

(defn- isSome-keq-ty [x y]
  (eqb (e/app* (const "Option.isSome" [lvl/zero]) bool-ty (e/app* (const "CljM.keq") x y)) btrue))

(def ^:private isSome-memC-lemmas
  {:vnil "CljM.isSome_memC_vnil"
   :vcons "CljM.isSome_memC_vcons"
   :appendC "CljM.isSome_memC_appendC"
   :bool-rec "CljM.isSome_memC_bool_rec"
   :encListC "CljM.isSome_memC_encListC"})

(defn prove-isSome-memC
  "Prove `gid : Option.isSome (CljM.memC x it) = true` structurally over `it`."
  [ops ps gid {:keys [x it]}]
  (prove-chain-struct ops ps gid
                      {:arg x
                       :it it
                       :goal-ty #(isSome-memC-ty x %)
                       :elem-ty #(isSome-keq-ty x %)
                       :forall-body #(isSome-keq-ty x (e/app % (e/bvar 0)))
                       :lemmas isSome-memC-lemmas}))

(defn- as-vset
  "Unfold `s` if it is a `wenc_*` set encoder so `CljM.V.vset it` is exposed; return `it` or nil."
  [_ops ps gid s]
  (let [s (beta s)]
    (if (= "CljM.V.vset" (head-name s))
      (first (args s))
      (let [hn (head-name s)]
        (when (and hn (str/starts-with? hn "CljM.wenc_"))
          (let [s2 (r/unfold-head-once (:env ps) s (:lctx (goal ps gid)) nil)]
            (when (and s2 (= "CljM.V.vset" (head-name s2)))
              (first (args s2)))))))))

(defn by-conj1-vset
  "Rewrite `CljM.conj1 s x` (at head or inside `Option.bind`) using `CljM.conj1_vset_some`
   when `s` is a `vset` and `CljM.memC x it` answers. Returns updated `ps` or nil."
  [{:keys [new-goal by attempt] :as ops} ps gid {:keys [ty P mk t]}]
  (let [bind? (= "Option.bind" (head-name t))
        [α β m g] (if bind? (args t) [nil nil t nil])
        m (beta m)]
    (when (= "CljM.conj1" (head-name m))
      (let [[s x] (args m)]
        (when-let [it (as-vset ops ps gid s)]
          (attempt
           #(let [lctx (:lctx (goal ps gid))
                  mty (isSome-memC-ty x it)
                  [ps hm] (new-goal ps gid mty)
                  ps (if-let [pf (cached-goal-proof lctx mty)]
                       ((:close ops) ps hm pf)
                       (when-let [ps (prove-isSome-memC ops ps hm {:x x :it it})]
                         (cache-proved! ps hm lctx mty)))]
              (when ps
                (let [vset-it (e/app (const "CljM.V.vset") it)
                      app-it (e/app* (const "CljM.appendC") it (e/app* (const "CljM.V.vcons") x vnil))
                      q (e/app* (const "Option.getD" [lvl/zero]) bool-ty (e/app* (const "CljM.memC") x it) bfalse)
                      res-it (e/app* (const "Bool.rec" [one]) (e/lam "_" bool-ty V :default) app-it it q)
                      m2 (e/app* (const "Option.some" [lvl/zero]) V (e/app (const "CljM.V.vset") res-it))
                      eq-pf (e/app* (const "CljM.conj1_vset_some") it x (e/mvar hm))]
                  (if bind?
                    (let [bind (e/get-app-fn t)
                          t2 (e/app* bind α β m2 g)
                          congr (e/app* (const "congrArg" [one one]) (option V) ty
                                        (e/app* (const "CljM.conj1") vset-it x) m2
                                        (e/lam "z" (option V) (e/app* bind α β (e/bvar 0) g) :default) eq-pf)]
                      (by ps gid "CljM.ans_congr" [ty P t t2 congr] [(mk t2)]))
                    (by ps gid "CljM.ans_congr" [ty P t m2 eq-pf] [(mk m2)])))))))))))

;; ── Closed Bool fast-path & finite-atom casing (`W.rec`) ────────────────────────────────

(defn- skip-closed-bool?
  "Avoid brute-force evaluating deep closed `and`/`every?` chains in `closed-bool-proof`;
   let `by-and-truthy`/`by-every-truthy` decompose them linearly instead."
  [x]
  (let [x (beta x)]
    (when (= "CljM.truthy" (head-name x))
      (let [[o] (args x)
            inner (if (= "Option.getD" (head-name o)) (second (args o)) o)]
        (boolean (or (and-truthy-match inner)
                     (= "CljM.every" (head-name inner))
                     (map-truthy-bind-match inner)))))))

(defn closed-bool-proof
  "Close a small closed `x = true` goal directly via cached kernel reduction (`Eq.refl true`),
   returning updated `ps` or nil."
  [{:keys [capped close]} ps gid ty]
  (when (and (= "Eq" (head-name ty)) (closed? ty))
    (let [[α x b] (args ty)]
      (when (and (= bool-ty α) (= btrue b)
                 (not (skip-closed-bool? x))
                 (= "Bool.true" (closed-val capped (:env ps) x 3000)))
        (close ps gid (refl btrue))))))

(def ^:private fresh-atom-id (atom 8000000000))

(defn- replace-subterm [x target repl]
  (k/replace x (fn [y _] (not (e/has-fvar-flag y)))
             (fn [y _] (when (= y target) repl))))

(defn- stuck-key-atoms
  "Find finite-type atoms (`<= 8` constructors) in the key/operand positions of a stuck op `m`."
  [env lctx m]
  (let [hn (head-name m)
        as (args m)
        targets (case hn
                  ("CljM.get" "CljM.get3" "CljM.assoc" "CljM.dissoc" "CljM.containsQ" "CljM.findE")
                  (when (>= (count as) 2) [(nth as 1)])
                  ("CljM.eq" "CljM.neq" "CljM.keq" "CljM.lt" "CljM.le" "CljM.gt" "CljM.ge"
                   "CljM.add" "CljM.sub" "CljM.inc" "CljM.dec")
                  as
                  nil)]
    (when (seq targets)
      (->> targets
           (mapcat #(or (fin/atoms env lctx %) []))
           (filter #(<= (count (second %)) 8))
           distinct
           vec))))

(defn- intro-and-prove
  "Introduce `n` reverted hypotheses on `g`, closing immediately if any specialized hypothesis
   reduces to `false = true` or `true = false`, else calling `prove`."
  [{:keys [capped close run prove]} ps g n]
  (let [ps (if (pos? n)
             (first (run ps g (apply list 'intro (map #(symbol (str "ha" %)) (range n)))))
             (assoc ps :goals [g]))
        g (first (:goals ps))
        lctx (:lctx (goal ps g))
        ty (:type (goal ps g))
        ;; check if any newly specialized hypothesis is now closed false=true / true=false
        contra (some (fn [[id d]]
                       (when (and (= :local (:tag d)) (= "Eq" (head-name (:type d))) (closed? (:type d)))
                         (let [[α l r] (args (:type d))]
                           (when (and (= bool-ty α) (#{"Bool.true" "Bool.false"} (head-name r)))
                             (let [v (closed-val capped (:env ps) l whnf-hb)]
                               (when (and (#{"Bool.true" "Bool.false"} v) (not= v (head-name r)))
                                 [id v]))))))
                     lctx)]
    (if contra
      (let [[id v] contra
            lem (if (= "Bool.false" v) "CljM.fin_ft" "CljM.fin_tf")]
        (close ps g (e/app* (const lem) ty (e/fvar id))))
      (prove ps g))))

(defn- dep-eq-hyps [lctx a]
  (vec (sort-by first
                (keep (fn [[id d]]
                        (when (and (= :local (:tag d)) (nil? (:value d))
                                   (= "Eq" (head-name (:type d)))
                                   (mentions-term? (:type d) a))
                          [id (:type d)]))
                      lctx))))

(defn by-case-finite-atom
  "Split `gid` on a finite-type atom `a : W` (`<= 8` constructors) appearing in a stuck op `m`
   using `W.rec`, specializing any hypotheses mentioning `a` into each branch. Returns updated
   `ps` or nil."
  [{:keys [step! new-goal close no-split?] :as ops} ps gid t]
  (let [m (if (= "Option.bind" (head-name t)) (beta (nth (args t) 2)) t)
        g (when-not no-split? (goal ps gid))
        lctx (:lctx g)
        [a ctors] (when g (first (stuck-key-atoms (:env ps) lctx m)))
        aty (when (and a (seq ctors)) (fin/atom-type lctx a))]
    (when (and aty (e/const? aty))
      (step!)
      (let [dep (dep-eq-hyps lctx a)
            T (reduce (fn [acc [_ hty]] (e/forall' "h" hty acc :default)) (:type g) (reverse dep))
            fid (swap! fresh-atom-id inc)
            body (e/abstract1 (replace-subterm T a (e/fvar fid)) fid)
            motive (e/lam "a" aty body :default)
            rec-c (e/const' (name/from-string (str (name/->string (e/const-name aty)) ".rec")) [lvl/zero])
            [ps gids] (reduce (fn [[ps acc] c]
                                (let [branch-ty (e/instantiate1 body (e/const' c []))
                                      [ps bg] (new-goal ps gid branch-ty)]
                                  [ps (conj acc bg)]))
                              [ps []] ctors)
            rec-app (apply e/app* rec-c motive (concat (map e/mvar gids) [a]))
            proof (apply e/app* rec-app (map (comp e/fvar first) dep))
            ps (close ps gid proof)]
        (reduce (fn [ps bg] (intro-and-prove ops ps bg (count dep))) ps gids)))))

(defn simplify-truthy-cond
  "Reduce `CljM.truthy c` inside a `Bool.rec` condition when `c` is a `vbool` or reduces to a
   Bool constructor; returns the simplified Bool expr or nil."
  [ops ps gid c]
  (when (= "CljM.truthy" (head-name c))
    (let [inner (first (args c))]
      (if (= "CljM.V.vbool" (head-name inner))
        (first (args inner))
        (when-let [w (whnf-op ops ps gid c)]
          (when (#{"Bool.true" "Bool.false"} (head-name w)) w))))))

(defn try-bind-step
  "Deep-model preprocessing for `prove-bind`: guard/and/or/every?/lazy-unfold/whnf/conj1/
   keyed-eq/finite-key dispatch. Returns updated `ps` or nil to fall through to standard cases."
  [{:keys [reduce-to attempt simp-bind] :as ops} ps gid {:keys [β mk t] :as v}]
  (let [[α _ m f] (args t)
        m (beta m)
        bind (e/get-app-fn t)
        mk-bind (fn [ty1 ty2 x g] (e/app* bind ty1 ty2 x g))]
    (or (by-check-truthy ops ps gid v)
        (by-and-truthy ops ps gid v)
        (by-or-reduce ops ps gid v)
        (by-bind-and-true ops ps gid v)
        (by-every-truthy ops ps gid v)
        (when-let [m2 (unfold-model-head ps gid m)] (reduce-to ps gid (mk (mk-bind α β m2 f))))
        (when-let [m2 (whnf-op ops ps gid m)] (reduce-to ps gid (mk (mk-bind α β m2 f))))
        (when-let [m2 (step-chain-op ops ps gid m)] (reduce-to ps gid (mk (mk-bind α β m2 f))))
        (by-conj1-vset ops ps gid v)
        (when (keyed-eq-op? m) (attempt #(simp-bind ps gid v t)))
        (when (finite-key-lookup? (:env ps) (:lctx (goal ps gid)) m)
          (by-case-finite-atom ops ps gid t)))))

(defn try-answer-step
  "Deep-model preprocessing for `prove-answer`: lazy unfold, whnf-op, chain stepping,
   every?, conj1-vset, and memC. Returns updated `ps` or nil."
  [{:keys [reduce-to] :as ops} ps gid {:keys [kind mk t hn] :as v}]
  (let [hn (or hn (head-name t))]
    (or (when-let [t2 (unfold-model-head ps gid t)] (reduce-to ps gid (mk t2)))
        (when-let [t2 (whnf-op ops ps gid t)] (reduce-to ps gid (mk t2)))
        (when-let [t2 (step-chain-op ops ps gid t)] (reduce-to ps gid (mk t2)))
        (by-every-truthy ops ps gid v)
        (by-conj1-vset ops ps gid v)
        (when (and (= :some kind) (= "CljM.memC" hn))
          (prove-isSome-memC ops ps gid {:x (first (args t)) :it (second (args t))})))))
