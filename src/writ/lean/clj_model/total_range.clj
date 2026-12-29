(ns writ.lean.clj-model.total-range
  "Range-wide `List.all` implication (`CljM.all_range0_imp`, `CljM.all_range0_false_of`),
   hypothesis-guided element closure (`reduce-hyp`, `close-from-hyp`), and sound proof-term
   memoization for `clj_model_total` (writ.lean.clj-model.total)."
  (:require [writ.lean.clj-model.total-terms :refer [const one bool-ty btrue bfalse head-name args eqb beta nat nat-lt unboxed range0? range0-all replace-in def-reduce find-any-cond find-any-ite decide-atom nat-eq-decide? fvar-ids]]
            [writ.lean.expr :as e]
            [writ.lean.meta :as meta]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as tp]))

(def ^:dynamic *imply-hyp*
  "In `prove-range0-imply`: the local id of the element hypothesis `hq : q (Int.ofNat k) = true`
   used to close `p (Int.ofNat k) = true` without case-splitting vector elements."
  nil)

(def ^:dynamic *proved*
  "An atom of `{goal-type [[proof fv-decls] ...]}` for small reusable subgoals (`prove-prop`,
   `allL` answer checks, `all_range0_imp`/`false_of`) proved in one run of `clj_model_total`.
   Reused only when every free variable in `proof` is present in the current local context with
   the same type and value."
  nil)

(defn- goal [ps gid] (tp/current-goal (assoc ps :goals [gid])))

(defn- new-goal [ps gid ty] (tp/fresh-mvar ps ty (:lctx (goal ps gid))))

(defn- close [ps gid term] (tp/assign-mvar ps gid {:kind :exact :term term}))

(defn- fv-matches? [lctx [id [t v]]]
  (when-let [d (get lctx id)]
    (and (= t (:type d)) (= v (:value d)))))

(defn cached-proof
  "Close gid from `*proved*` when an already-proved term of the same type has every free
   variable present in gid's context with the same type and value; else nil."
  [ps gid]
  (when *proved*
    (let [{:keys [type lctx]} (goal ps gid)]
      (when-not (e/has-mvar? type)
        (some (fn [[pf fv-decls]]
                (when (every? #(fv-matches? lctx %) fv-decls)
                  (close ps gid pf)))
              (get @*proved* type))))))

(defn- extract-fv-decls [lctx term]
  (let [fvs (fvar-ids term)]
    (when (every? #(contains? lctx %) fvs)
      (into {} (map (fn [id] (let [d (get lctx id)] [id [(:type d) (:value d)]]))) fvs))))

(defn remember-proof!
  "Save gid's proved term in `*proved*` when it is closed w.r.t. metavariables and all its
   free variables are locals of gid's context."
  [ps gid]
  (when *proved*
    (let [{:keys [type lctx]} (goal ps gid)]
      (when (and (not (e/has-mvar? type)) (< (count (get @*proved* type)) 4))
        (let [mctx (:meta-mctx ps)
              term (meta/zonk-expr mctx (e/mvar gid))]
          (when (and (not (e/has-mvar? term)) (meta/closed-expr? mctx term))
            (when-let [fv-decls (extract-fv-decls lctx term)]
              (swap! *proved* update type (fnil conj []) [term fv-decls]))))))))

(defn with-proof-cache
  "Close gid from `*proved*` if cached, else run `(f)` and remember the proved term."
  [ps gid f]
  (or (cached-proof ps gid)
      (when-let [ps' (f)]
        (remember-proof! ps' gid)
        ps')))

(defn- step-hyp-cond [ops ps gid t pf x]
  (let [[motive a b c] (args x)]
    (when-let [[side ps' hc] (binding [*imply-hyp* nil] ((:decided-open ops) ps gid c))]
      (let [branch (if (= :t side) b a)
            t' (def-reduce (replace-in t x branch))]
        (if (nil? hc)
          [ps t' pf]
          (let [α (e/lam-body motive)
                P (e/lam "z" α (replace-in t x (e/bvar 0)) :default)
                lem (if (= :t side) "CljM.hyp_cond_true" "CljM.hyp_cond_false")]
            [ps' t' (e/app* (const lem) α P a b c hc pf)]))))))

(defn- step-hyp-ite [ops ps gid t pf x]
  (let [[α p inst a b] (args x)]
    (when-let [[side ps' hp] (binding [*imply-hyp* nil] ((:prop-decided ops) ps gid p))]
      (let [branch (if (= :t side) a b)
            t' (def-reduce (replace-in t x branch))
            P (e/lam "z" α (replace-in t x (e/bvar 0)) :default)
            eq-pf (e/app* (const (if (= :t side) "if_pos" "if_neg") [one]) p inst hp α a b)]
        [ps' t' (e/app* (const "CljM.hyp_congr") α P x branch eq-pf pf)]))))

(defn- step-hyp [ops ps gid t pf]
  (if-let [x (find-any-cond t)]
    (if-let [r (step-hyp-cond ops ps gid t pf x)] [:step r] [:stuck x])
    (when-let [ix (find-any-ite t)]
      (when-let [r (step-hyp-ite ops ps gid t pf ix)] [:step r]))))

(defn- reduce-hyp
  "[ps t pf x]: reduce Bool hypothesis `pf : t = true` in gid's context by definitional steps
   (`def-reduce`) and collapsing each decided `Bool.rec` (`CljM.hyp_cond_true`/`false`) or
   `ite` (`if_pos`/`if_neg` + `CljM.hyp_congr`); x is the first undecided `Bool.rec` left in
   t, or nil."
  [ops ps gid t pf]
  (loop [ps ps, t (def-reduce t), pf pf, n 16]
    (if (or (zero? n) (#{"Bool.true" "Bool.false"} (head-name t)))
      [ps t pf nil]
      (let [[tag v] (step-hyp ops ps gid t pf)]
        (case tag
          :step (let [[ps' t' pf'] v] (recur ps' t' pf' (dec n)))
          :stuck [ps t pf v]
          [ps t pf nil])))))

(defn- match-reduced-hyp
  "Close gid (`goal-lhs = true`) from reduced hypothesis `pf : t = true` when it is false
   (absurd) or equals `goal-lhs` (up to `def-reduce`), else nil."
  [ps gid t pf]
  (let [ty (:type (goal ps gid))
        goal-lhs (second (args ty))]
    (cond (= "Bool.false" (head-name t)) (close ps gid (e/app* (const "CljM.fin_ft") ty pf))
          (or (= t goal-lhs) (= t (def-reduce goal-lhs))) (close ps gid pf)
          :else nil)))

(declare close-from-hyp)

(defn- split-hyp-branch [ops ps g depth subst?]
  (let [{:keys [run arith-form attempt]} ops
        [ps [g]] (run ps g '(intro hsp))
        [ps g] (arith-form ps g ["hsp"])]
    (if (nil? g)
      ps
      (or (close-from-hyp ops ps g (dec depth))
          (when subst?
            (attempt #(let [[ps [g & more]] (run ps g '(subst_vars))]
                        (when (and g (empty? more))
                          (first (run ps g '(simp_all [clj_model Option.map_some Option.getD_some]) true))))))))))

(defn- split-hyp-cond
  "Split gid on arithmetic decision c0 (`CljM.by_cases_bool`) while closing from `*imply-hyp*`:
   each branch puts its new hypothesis in arithmetic form and retries `close-from-hyp`; on an
   `i = k` equality branch (`nat-eq-decide?`), also tries substituting k and simplifying."
  [ops ps gid c0 depth]
  (let [ty (:type (goal ps gid))
        [ps gf] (new-goal ps gid (e/forall' "hsp" (eqb c0 bfalse) ty :default))
        [ps gt] (new-goal ps gid (e/forall' "hsp" (eqb c0 btrue) ty :default))
        ps (close ps gid (e/app* (const "CljM.by_cases_bool") ty c0 (e/mvar gf) (e/mvar gt)))]
    (when-let [ps (split-hyp-branch ops ps gf depth false)]
      (split-hyp-branch ops ps gt depth (nat-eq-decide? c0)))))

(defn- simp-hyp [ops ps gid t pf]
  (when-let [[t2 e] ((:simp-e ops) ps gid t)]
    (when (not= t t2)
      [t2 (if e
            (e/app* (const "CljM.hyp_congr") bool-ty (e/lam "b" bool-ty (e/bvar 0) :default) t t2 e pf)
            pf)])))

(defn- try-split-hyp [ops ps gid x depth]
  (when (and x (not ((:no-split? ops))) (pos? depth))
    (when-let [c0 (decide-atom (last (args x)))]
      (when (nat-eq-decide? c0)
        (split-hyp-cond ops ps gid c0 depth)))))

(defn close-from-hyp
  "Close gid (`_ = true`) by reducing `*imply-hyp*` in gid's context (`reduce-hyp`),
   simplifying the leaf if needed (`CljM.hyp_congr`, then reducing any new conditionals
   `simp-e` exposed), or splitting an undecided `i = k` equality inside it (`split-hyp-cond`,
   up to `depth` splits); nil when it does not close."
  [ops ps gid depth]
  (when-let [d (get (:lctx (goal ps gid)) *imply-hyp*)]
    (loop [ps ps, t (second (args (:type d))), pf (e/fvar *imply-hyp*), simped? false]
      (let [[ps t pf x] (reduce-hyp ops ps gid t pf)
            m (match-reduced-hyp ps gid t pf)
            s (when (and (nil? m) (nil? x) (not simped?)) (simp-hyp ops ps gid t pf))]
        (cond m m
              s (recur ps (first s) (second s) true)
              :else (try-split-hyp ops ps gid x depth))))))

(defn- prove-range0-imply
  "Close gid by `lem` (`CljM.all_range0_imp` or `CljM.all_range0_false_of`) applied to
   `{:lem :p :q :n :hq :hyp :goal}`: introduces `k < n` and `hq_elem : hyp (Int.ofNat k) = true`,
   clears the `range0-all` hypotheses, and proves `goal (Int.ofNat k) = true` with `*imply-hyp*`
   bound to `hq_elem`."
  [ops ps gid {:keys [lem p q n hq hyp goal-pred]}]
  (let [k-int (e/app (const "Int.ofNat") (e/bvar 1))
        ty (e/forall' "k" nat
                      (e/forall' "hk" (nat-lt (e/bvar 0) n)
                                 (e/forall' "hq_elem" (eqb (e/app hyp k-int) btrue)
                                            (eqb (e/app goal-pred (e/app (const "Int.ofNat") (e/bvar 2))) btrue)
                                            :default)
                                 :default)
                      :default)
        [ps h] (new-goal ps gid ty)
        ps (close ps gid (e/app* (const lem) p q n (e/fvar hq) (e/mvar h)))
        [ps [g]] ((:run ops) ps h '(intro k hk hq_elem))
        lctx (:lctx (goal ps g))
        hq-id (key (last (sort-by key (filter #(= :local (:tag (val %))) lctx))))
        r0-ids (sort (keep (fn [[id d]] (when (and (= :local (:tag d)) (range0-all (:type d))) id)) lctx))
        ps (reduce basic/clear (assoc ps :goals [g]) (reverse r0-ids))
        g (first (:goals ps))]
    (binding [*imply-hyp* hq-id]
      ((:prove-elem ops) ps g))))

(defn- range0-hyps
  "The [id q] of hypotheses `List.all (CljM.rangeL 0 1 n) q = b` in gid's context."
  [ps gid n b]
  (keep (fn [[id d]]
          (when (= :local (:tag d))
            (when-let [[n2 q b2] (range0-all (:type d))]
              (when (and (= b b2) (= n n2)) [id q]))))
        (:lctx (goal ps gid))))

(defn proved-all-false
  "[:f ps proof] of `c = false` when c (under `truthy (vbool _)`) is `List.all (range n) p`
   and a hypothesis `List.all (range n) q = false` in context has `p k = true → q k = true`
   for every k < n (`CljM.all_range0_false_of`); else nil."
  [ops ps gid c]
  (when-not ((:no-split? ops))
    (let [c0 (unboxed c)]
      (when (and (= "List.all" (head-name c0)) (range0? (second (args c0))))
        (let [[_ xs p] (args c0)
              n (last (args xs))
              [ps0 id0] (new-goal ps gid (eqb c bfalse))]
          (or (when-let [ps' (cached-proof ps0 id0)] [:f ps' (e/mvar id0)])
              (some (fn [[hq q]]
                      ((:attempt ops)
                       #(let [[ps id] (new-goal ps gid (eqb c bfalse))
                              ps ((:spent ops) 'all-range0-false
                                  (fn [] (prove-range0-imply ops ps id
                                                             {:lem "CljM.all_range0_false_of" :p p :q q :n n :hq hq :hyp p :goal-pred q})))]
                          (remember-proof! ps id)
                          [:f ps (e/mvar id)])))
                    (range0-hyps ps gid n false))))))))

(defn prove-all-from-hyp
  "Close gid, `List.all (range n) p = true`, from a hypothesis `List.all (range n) q = true`
   (`CljM.all_range0_imp`), or nil. Skipped for an `Option.isSome` answer check, which does not
   need an element hypothesis."
  [ops ps gid n p]
  (when (and (not ((:no-split? ops)))
             (not (and (e/lam? p) (= "Option.isSome" (head-name (beta (e/lam-body p)))))))
    (or (cached-proof ps gid)
        (some (fn [[hq q]]
                ((:attempt ops)
                 #(let [ps' ((:spent ops) 'all-range0-imp
                             (fn [] (prove-range0-imply ops ps gid
                                                        {:lem "CljM.all_range0_imp" :p p :q q :n n :hq hq :hyp q :goal-pred p})))]
                    (remember-proof! ps' gid)
                    ps')))
              (range0-hyps ps gid n true)))))
