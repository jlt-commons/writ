(ns writ.lean.clj-model.recursion
  "Conformance proofs of recursive models (writ.lean.clj-model G3).

   A recursive group runs as `CljM.fix<k> F fuel tag x…`, structural recursion on the fuel
   (`none` when it runs out). The conformance goal of a model that enters a group is, after the
   default computation (proof/compute-script), `Q (CljM.fix<k> F e tag a…)`: the group's result
   at the default fuel `e`, inside the context `Q` the entry puts it in (the result decoder).

   `CljM.fix<k>.induct`, proved once per k, is the adequacy argument:
     for an invariant `I` on arguments, a measure `μ` and a property `Q` of results, if one
     step of `F` establishes `Q` whenever its recursive calls on arguments in `I` of smaller
     measure do, then `Q (fix<k> F fuel t x…)` for every fuel above `μ t x…`.
   So no fuel arithmetic and no unfolding of the fixpoint at a symbolic fuel is needed: the step
   is proved with `self` abstract.

   The default choice, `prove-group!`:
   - μ is the first of `measures` whose decrease every step shows: the summed `CljM.weight` of
     the arguments (the measure the default fuel is built from, writ.lean.clj-model/recursion-forms,
     so `μ a… < e` holds at every entry), else the weight of one argument - 1 plus a rank of the
     member (an accumulator does not shrink; an arity calling the next keeps the data);
   - Q is the entry's context, the goal with the group call abstracted;
   - I is a disjunction of templates `∃ v…, x₁ = A₁[v…] ∧ … ∧ G₁[v…] ∧ …`, the shapes (and
     optional linear guards) the arguments take. The templates start from the entry's arguments,
     as functions of the parameters' variables; a recursive call whose arguments match no
     template adds a template, until one step from every template ends in calls on templates
     (at most `max-rounds`). When exact templates diverge on a scalar accumulator or a fixed
     counter/list + accumulator needs an inductive invariant, writ.lean.clj-model.recursion-gen
     synthesises guarded generalised templates.
   The step from template A is: case-split its List variables, unfold `F` with `self` abstract,
   compute with `clj_model`, split the `if`s, and close every remaining goal, a recursive call
   `Q (self t' y…)`, by the hypothesis: `y…` in `I` by matching a template (`clj_model_inv`,
   discharging `Int.ofNat` counter witnesses and linear guards via `omega`), the measure
   decrease by simp and omega.

   This proves recursion whose recursive calls are in a position `Q` reads (tail calls, as
   `loop`/`recur` always are, and calls whose result the step only needs to decode as `Q`
   does). A call whose result the step computes with (`(inc (len (next s)))`) needs a stronger
   `Q` than the entry's, which this does not guess; nor does it look inside a nested group.

   Ported from Ansatz's src/ansatz/clj_model/recursion.clj (Apache 2.0). See NOTICE."
  (:require [clojure.string :as str]
            [writ.lean.core :as a]
            [writ.lean.state :as state]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.meta.fvar-subst :as subst]
            [writ.lean.name :as name]
            [writ.lean.tc :as tc]
            [writ.lean.clj-model.recursion-dep :as rdep]
            [writ.lean.clj-model.recursion-gen :as rgen]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.extract :as extract]
            [writ.lean.tactic.match-eqns :as match-eqns]
            [writ.lean.tactic.proof :as tp]))

;; ── Expressions ─────────────────────────────────────────────────────────────────────────

(def ^:private nm rgen/nm)
(def ^:private c rgen/c)
(def ^:private l1 rgen/l1)
(def ^:private V rgen/V)
(def ^:private NatT rgen/NatT)
(def ^:private IntT rgen/IntT)
(def ^:private OptV (e/app (e/const' (nm "Option") [lvl/zero]) V))
(def ^:private const-app? rgen/const-app?)
(def ^:private fvars-in rgen/fvars-in)
(def ^:private template-key rgen/template-key)

(defn- arrows [doms cod] (reduce (fn [acc d] (e/forall' "_" d acc :default)) cod (reverse doms)))
(defn- self-type [k] (arrows (cons NatT (repeat k V)) OptV))

(def ^:private fresh (atom 7000000000))
(defn- fresh-id [] (swap! fresh inc))

(defn- pi
  "∀ binders, body. `binders` [[id name type] …], outermost first; a type may mention the
   fvars of earlier binders."
  [binders body]
  (reduce (fn [b [id n t]] (e/forall' n t (e/abstract1 b id) :default)) body (rseq (vec binders))))

(defn- lam*
  [binders body]
  (reduce (fn [b [id n t]] (e/lam n t (e/abstract1 b id) :default)) body (rseq (vec binders))))

(defn- nat-lt [a b]
  (e/app* (e/const' (nm "LT.lt") [lvl/zero]) NatT (c "instLTNat") a b))

(defn- nat-sub [a b]
  (e/app* (e/const' (nm "HSub.hSub") [lvl/zero lvl/zero lvl/zero]) NatT NatT NatT
          (e/app* (e/const' (nm "instHSub") [lvl/zero]) NatT (c "instSubNat")) a b))

(defn- eqV [a b] (e/app* (e/const' (nm "Eq") [l1]) V a b))
(defn- and* [ps] (reduce (fn [acc p] (e/app* (c "And") p acc)) (last ps) (reverse (butlast ps))))
(defn- or* [ps] (reduce (fn [acc p] (e/app* (c "Or") p acc)) (last ps) (reverse (butlast ps))))

(defn- sort-level-of [env ty]
  (let [st (tc/mk-tc-state env)]
    (e/sort-level (tc/cached-whnf st (tc/infer-type st ty)))))

;; ── The group call in a goal ────────────────────────────────────────────────────────────

(defn fix-call
  "The first `CljM.fix<k> F fuel tag a…` application in `x` (fully applied, k = 1…8), as
   {:k :F :fuel :tag :args :expr}, or nil."
  [x]
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (or (when (e/app? x)
                      (let [[h args] (e/get-app-fn-args x)]
                        (when (e/const? h)
                          (when-let [[_ k] (re-matches #"CljM\.fix(\d)" (name/->string (e/const-name h)))]
                            (let [k (parse-long k)]
                              (when (= (count args) (+ 3 k))
                                {:k k :F (nth args 0) :fuel (nth args 1) :tag (nth args 2)
                                 :args (vec (drop 3 args)) :expr x}))))))
                    (case (e/tag x)
                      :app (or (walk (e/app-fn x)) (walk (e/app-arg x)))
                      :lam (or (walk (e/lam-type x)) (walk (e/lam-body x)))
                      :forall (or (walk (e/forall-type x)) (walk (e/forall-body x)))
                      nil))))]
      (walk x))))

;; ── The generic lemma CljM.fix<k>.induct ────────────────────────────────────────────────

(defn- induct-name [k] (str "CljM.fix" k ".induct"))

(defn ensure-induct!
  "Prove `CljM.fix<k>.induct` once per env:
     ∀ F I Q μ, (∀ self t x…, I t x… → (∀ t' y…, I t' y… → μ t' y… < μ t x… → Q (self t' y…))
                              → Q (F self t x…))
              → ∀ fuel t x…, I t x… → μ t x… < fuel → Q (CljM.fix<k> F fuel t x…)
   by induction on the fuel: at 0 the measure bound is false, at n + 1 the fixpoint unfolds
   to `F (CljM.fix<k> F n)` and the step applies, its recursive calls by the induction
   hypothesis (μ t' y… < μ t x… < n + 1)."
  [k]
  (let [nme (induct-name k)]
    (when-not (env/lookup @state/lean-env (nm nme))
      (let [xs (mapv #(symbol (str "x" %)) (range 1 (inc k)))
            ys (mapv #(symbol (str "y" %)) (range 1 (inc k)))
            vt (fn [zs] (vec (mapcat (fn [z] [z 'CljM.V]) zs)))
            selft (list* '=> 'Nat (concat (repeat k 'CljM.V) ['(Option CljM.V)]))
            params ['F :- (list '=> selft selft)
                    'I :- (list* '=> 'Nat (concat (repeat k 'CljM.V) ['Prop]))
                    'Q :- '(=> (Option CljM.V) Prop)
                    'mu :- (list* '=> 'Nat (concat (repeat k 'CljM.V) ['Nat]))
                    'step :- (list 'forall (into ['self selft 't 'Nat] (vt xs))
                                   (list '=> (list* 'I 't xs)
                                         (list 'forall (into ['t2 'Nat] (vt ys))
                                               (list '=> (list* 'I 't2 ys) (list '< (list* 'mu 't2 ys) (list* 'mu 't xs))
                                                     (list 'Q (list* 'self 't2 ys))))
                                         (list 'Q (list* 'F 'self 't xs))))
                    'fuel :- 'Nat]
            prop (list 'forall (into ['t 'Nat] (vt xs))
                       (list '=> (list* 'I 't xs) (list '< (list* 'mu 't xs) 'fuel)
                             (list 'Q (list* (symbol (str "CljM.fix" k)) 'F 'fuel 't xs))))
            intro-x (list* 'intro 't (concat xs '[hI hmu]))
            tactics ['(induction fuel)
                     intro-x '(omega)
                     '(rename_i n ih) intro-x (list 'rw [(symbol (str "CljM.fix" k ".eq_2"))])
                     '(apply step) '(exact hI)
                     (list* 'intro 't2 (concat ys '[hI2 hlt])) '(apply ih) '(exact hI2) '(omega)]]
        (binding [a/*verbose* false]
          (a/prove-theorem (symbol nme) params prop tactics))))
    nme))

;; ── Templates, I, μ, Q ──────────────────────────────────────────────────────────────────

(defn- template
  "A template from argument expressions `args` in the local context `lctx`: its variables are
   the fvars of `args` with their names and types, but for the group's context `ctx` (fixed, not
   a variable of the template)."
  [lctx ctx args]
  (let [fixed (set (map first ctx))
        ids (remove fixed (distinct (mapcat fvars-in args)))]
    {:vars (mapv (fn [id] (let [d (get lctx id)] [id (or (:name d) (str "v" id)) (:type d)])) ids)
     :args (vec args)
     :guards []}))

(defn- disjunct
  "`∃ v…, x₁ = A₁ ∧ … ∧ G₁ ∧ …` for template `tm` and argument expressions `xs`."
  [env {:keys [vars args guards]} xs]
  (let [body (and* (into (mapv eqV xs args) guards))]
    (reduce (fn [b [id n t]]
              (e/app* (e/const' (nm "Exists") [(sort-level-of env t)]) t
                      (e/lam n t (e/abstract1 b id) :default)))
            body (rseq vars))))

(defn- inv-app [env templates xs] (or* (mapv #(disjunct env % xs) templates)))

(defn- weight [x] (e/app (c "CljM.weight") x))

(defn- measures
  "The measures tried for a group of k arguments and m members, in order:
   - the summed weight of the arguments (no accumulator: every call walks into its data);
   - for each position i, the weight of argument i - 1 (one argument shrinks on every call,
     including mutual recursion with an accumulator), and when m > 1, also plus m - 1 - t (a
     call to a later member on the same data, `([xs] (f xs 0))`, decreases the second part).
   The default fuel bounds the entry's data weight + 1, which the - 1 leaves room for."
  [k m]
  (into [{:sum true}]
        (concat (map (fn [i] {:pos i :m 1}) (range k))
                (when (> m 1) (map (fn [i] {:pos i :m m}) (range k))))))

(defn- mu-app [mu t xs]
  (if (:sum mu)
    (reduce rgen/nat-add (map weight xs))
    (rgen/nat-add (nat-sub (weight (nth xs (:pos mu))) (rgen/nat-lit 1))
                  (nat-sub (rgen/nat-lit (dec (:m mu))) t))))

(defn- binders [k]
  (let [t [(fresh-id) "t" NatT]
        xs (mapv (fn [i] [(fresh-id) (str "x" i) V]) (range 1 (inc k)))]
    [t xs]))

(defn- inv-lam [env templates k]
  (let [[t xs] (binders k)]
    (lam* (cons t xs) (inv-app env templates (mapv (comp e/fvar first) xs)))))

(defn- mu-lam [mu k]
  (let [[t xs] (binders k)]
    (lam* (cons t xs) (mu-app mu (e/fvar (first t)) (mapv (comp e/fvar first) xs)))))

(defn- q-lam [{:keys [q-body r-id]}] (lam* [[r-id "r" OptV]] q-body))
(defn- q-app [{:keys [q-body r-id]} x] (e/instantiate1 (e/abstract1 q-body r-id) x))

;; ── The tactic clj_model_inv: `I t y…` by a template ────────────────────────────────────

(defn- run [ps tac] (a/run-tactic ps tac))

(defn- attempt [ps tac]
  (try (a/run-tactic ps tac)
       (catch clojure.lang.ExceptionInfo ex
         (if (#{:tactic-error :elab-error} (:kind (ex-data ex))) nil (throw ex)))))

(defn- local-id [g n] (let [n (name/binder n)] (last (keep (fn [[id d]] (when (= n (:name d)) id)) (sort-by key (:lctx g))))))

(defn- match-pattern
  "First-order match of `pat` (its loose bvars ≥ `depth` are the pattern variables, bvar
   `depth + i` the i-th innermost) against the closed `target`. Returns {i expr} or nil.
   An `Int.ofNat (bvar i)` pattern also matches a non-`Int.ofNat` `Int` target `t` with
   candidate witness `Int.toNat t` (whose equality `t = Int.ofNat (Int.toNat t)` is then
   discharged by `omega` when `0 ≤ t`)."
  [pat target]
  (let [subst (volatile! {})
        bind! (fn [i v]
                (and (not (e/has-loose-bvars? v))
                     (if-let [old (get @subst i)] (= old v) (do (vswap! subst assoc i v) true))))]
    (letfn [(go [p t depth]
                (cond
                  (and (e/bvar? p) (>= (e/bvar-idx p) depth))
                  (bind! (- (e/bvar-idx p) depth) t)

                  (and (rgen/nat-to-int-arg p)
                       (let [a (rgen/nat-to-int-arg p)] (and (e/bvar? a) (>= (e/bvar-idx a) depth))))
                  (bind! (- (e/bvar-idx (rgen/nat-to-int-arg p)) depth)
                         (or (rgen/nat-to-int-arg t) (rgen/int-to-nat t)))

                  (not= (e/tag p) (e/tag t)) false
                  :else
                  (case (e/tag p)
                    :app (and (go (e/app-fn p) (e/app-fn t) depth) (go (e/app-arg p) (e/app-arg t) depth))
                    :lam (and (go (e/lam-type p) (e/lam-type t) depth) (go (e/lam-body p) (e/lam-body t) (inc depth)))
                    :forall (and (go (e/forall-type p) (e/forall-type t) depth)
                                 (go (e/forall-body p) (e/forall-body t) (inc depth)))
                    (= p t))))]
      (when (go pat target 0) @subst))))

(defn- prove-prop
  "Prove `prop` in goal `g`'s local context (from `ps`) by `omega`, falling back to
   `simp_all [clj_model List.length]` + `omega` (excluding `hrec` when present). Returns
   the extracted proof term, or nil."
  [ps g prop]
  (let [ps0 (assoc ps :goals [])
        [ps1 mid] (tp/fresh-mvar ps0 prop (:lctx g))
        ps1 (assoc ps1 :root-mvar mid :goals [mid])
        simp-args (cond-> [(symbol "clj_model") 'List.length]
                    (local-id g "hrec") (conj '-hrec))
        solved (or (when-let [ps2 (attempt ps1 '(omega))]
                     (when (empty? (:goals ps2)) ps2))
                   (when-let [ps2 (attempt ps1 (list 'simp_all simp-args))]
                     (if (empty? (:goals ps2))
                       ps2
                       (when-let [ps3 (attempt ps2 '(omega))]
                         (when (empty? (:goals ps3)) ps3)))))]
    (when solved
      (extract/extract solved))))

(def ^:private unary-v-ctors
  #{"CljM.V.vvec" "CljM.V.vlist" "CljM.V.vset" "CljM.V.vmap" "CljM.V.vumap" "CljM.V.vrep"})

(defn- congr1 [dom cod a b f h]
  (e/app* (e/const' (nm "congrArg") [l1 l1]) dom cod a b f h))

(defn- eq-trans [ty a b c h1 h2]
  (e/app* (e/const' (nm "Eq.trans") [l1]) ty a b c h1 h2))

(defn- prove-eq-v
  "Prove `lhs = rhs : CljM.V` in goal `g`'s context: `Eq.refl` when identical, else lifting
   `Int` equalities proved by `omega` through `CljM.V` constructors via `congrArg`."
  [ps g lhs rhs]
  (cond
    (= lhs rhs)
    (e/app* (e/const' (nm "Eq.refl") [l1]) V lhs)

    (and (const-app? lhs "CljM.V.vlong" 1) (const-app? rhs "CljM.V.vlong" 1))
    (let [a (e/app-arg lhs) b (e/app-arg rhs)]
      (when-let [h (prove-prop ps g (rgen/int-eq a b))]
        (congr1 IntT V a b (c "CljM.V.vlong") h)))

    (and (const-app? lhs "CljM.V.vcons" 2) (const-app? rhs "CljM.V.vcons" 2))
    (let [[hl tl] (const-app? lhs "CljM.V.vcons" 2)
          [hr tr] (const-app? rhs "CljM.V.vcons" 2)]
      (when-let [hh (prove-eq-v ps g hl hr)]
        (when-let [ht (prove-eq-v ps g tl tr)]
          (let [mid (e/app* (c "CljM.V.vcons") hr tl)
                h1 (congr1 V V hl hr (e/lam "z" V (e/app* (c "CljM.V.vcons") (e/bvar 0) tl) :default) hh)
                h2 (congr1 V V tl tr (e/app (c "CljM.V.vcons") hr) ht)]
            (eq-trans V lhs mid rhs h1 h2)))))

    (and (const-app? lhs "CljM.V.vlseq" 2) (const-app? rhs "CljM.V.vlseq" 2))
    (let [[ol al] (const-app? lhs "CljM.V.vlseq" 2)
          [or' ar] (const-app? rhs "CljM.V.vlseq" 2)]
      (when (= ol or')
        (when-let [h (prove-eq-v ps g al ar)]
          (congr1 V V al ar (e/app (c "CljM.V.vlseq") ol) h))))

    (and (e/app? lhs) (e/app? rhs) (= (e/app-fn lhs) (e/app-fn rhs))
         (e/const? (e/app-fn lhs)) (unary-v-ctors (name/->string (e/const-name (e/app-fn lhs)))))
    (when-let [h (prove-eq-v ps g (e/app-arg lhs) (e/app-arg rhs))]
      (congr1 V V (e/app-arg lhs) (e/app-arg rhs) (e/app-fn lhs) h))

    :else nil))

(defn- eq-v-app [q]
  (when-let [[ty lhs rhs] (const-app? q "Eq" 3)]
    (when (= ty V) [lhs rhs])))

(defn- peel-disjunct [d]
  (let [[exs body] (loop [x d acc []]
                     (if-let [[t p] (const-app? x "Exists" 2)]
                       (recur (e/lam-body p) (conj acc [(first (e/const-levels (e/get-app-fn x))) t p]))
                       [acc x]))
        conjs (loop [x body acc []]
                (if-let [[p q] (const-app? x "And" 2)] (recur q (conj acc p)) (conj acc x)))]
    [exs conjs]))

(defn- match-disjunct-eqs [eqs m]
  (let [subst (reduce (fn [s q]
                        (when s
                          (when-let [[x pat] (eq-v-app q)]
                            (when-let [s2 (match-pattern pat x)]
                              (when (every? (fn [[i v]] (or (not (contains? s i)) (= v (get s i)))) s2)
                                (merge s s2))))))
                      {} eqs)]
    (when (and subst (= m (count subst)))
      (mapv #(get subst (- m 1 %)) (range m)))))

(defn- prove-conjuncts [ps g inst-conjs]
  (let [proofs (reduce (fn [acc q]
                         (if-let [pr (if-let [[lhs rhs] (eq-v-app q)]
                                       (prove-eq-v ps g lhs rhs)
                                       (prove-prop ps g q))]
                           (conj acc pr)
                           (reduced nil)))
                       [] inst-conjs)]
    (when proofs
      (second (reduce (fn [[acc-p acc-pr] [cp cpr]]
                        [(e/app* (c "And") cp acc-p)
                         (e/app* (c "And.intro") cp acc-p cpr acc-pr)])
                      [(last inst-conjs) (last proofs)]
                      (reverse (map vector (butlast inst-conjs) (butlast proofs))))))))

(defn- prove-disjunct
  "A proof of the disjunct `d` (`∃ v…, x = A ∧ … ∧ G …` with the x concrete), or nil."
  [ps g d]
  (let [[exs conjs] (peel-disjunct d)
        m (count exs)]
    (when-let [ws (match-disjunct-eqs (filterv eq-v-app conjs) m)]
      (when-let [conj-proof (prove-conjuncts ps g (mapv #(e/instantiate % ws) conjs))]
        (reduce (fn [acc i]
                  (let [[u t p] (nth exs i)
                        p' (e/instantiate p (subvec ws 0 i))]
                    (e/app* (e/const' (nm "Exists.intro") [u]) t p' (nth ws i) acc)))
                conj-proof (reverse (range m)))))))

(defn- prove-inv
  "A proof of the disjunction `goal` by its first disjunct that a template matches, or nil."
  [ps g goal]
  (let [ds (loop [x goal acc []]
             (if-let [[p q] (const-app? x "Or" 2)] (recur q (conj acc [p q])) (conj acc [x nil])))]
    (some (fn [i]
            (when-let [pr (prove-disjunct ps g (first (nth ds i)))]
              (let [pr (if (< i (dec (count ds)))
                         (let [[p q] (nth ds i)] (e/app* (c "Or.inl") p q pr))
                         pr)]
                (reduce (fn [acc j] (let [[p q] (nth ds j)] (e/app* (c "Or.inr") p q acc)))
                        pr (reverse (range i))))))
          (range (count ds)))))

(defn- inv-tactic
  "`clj_model_inv`: close a goal `I t y…` (a disjunction of templates) by the template that
   matches `y…`."
  [ps _]
  (let [g (tp/current-goal ps)
        _ (when-not g (throw (ex-info "Tactic error: clj_model_inv: no goals" {:kind :tactic-error})))
        goal (:type g)]
    (if-let [pr (prove-inv ps g goal)]
      (basic/exact ps pr)
      (throw (ex-info "Tactic error: clj_model_inv: no template matches" {:kind :tactic-error})))))

(a/register-tactic! 'clj_model_inv inv-tactic)

;; ── Proving a group ─────────────────────────────────────────────────────────────────────

(def max-rounds
  "How often a recursive call's arguments may add a template before the group is given up."
  4)

(defn- on-goal
  "Run `f` on goal `gid` of `ps` alone; returns `f`'s value with the other goals restored, or
   `f`'s value as is when it is not a proof state (nil, a marker)."
  [ps gid f]
  (let [others (vec (remove #{gid} (:goals ps)))
        r (f (assoc ps :goals [gid]))]
    (if (map? r) (assoc r :goals (into (vec (:goals r)) others)) r)))

(defn- finish
  "Add the theorem `cname : goal` proved by the solved `ps` to `ps`'s env; the new env."
  [ps cname goal]
  (extract/verify ps)
  (env/check-constant (:env ps) (env/mk-thm (nm cname) [] goal (extract/extract ps))))

(defn- self-call
  "The arguments [t y…] of the first application of the fvar `self-id` in `x`, or nil."
  [x self-id k]
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (or (when (e/app? x)
                      (let [[h args] (e/get-app-fn-args x)]
                        (when (and (e/fvar? h) (= self-id (e/fvar-id h)) (= (count args) (inc k))) args)))
                    (case (e/tag x)
                      :app (or (walk (e/app-fn x)) (walk (e/app-arg x)))
                      :lam (or (walk (e/lam-type x)) (walk (e/lam-body x)))
                      nil))))]
      (walk x))))

(defn- list-type? [t] (let [h (e/get-app-fn t)] (and (e/const? h) (= "List" (name/->string (e/const-name h))))))

(defn- step-statement
  "∀ c… a… g…, ∀ self t, (∀ t' y…, I y… → μ t' y… < μ t A… → Q (self t' y…)) → Q (F self t A…),
   c… the group's context, g… the template's guards."
  [env {:keys [k F ctx] :as grp} mu templates tm]
  (let [vars (mapv (fn [[id _ t] i] [id (str "a" i) t]) (:vars tm) (range))
        gbinders (mapv (fn [g i] [(fresh-id) (str "g" i) g]) (:guards tm) (range))
        self [(fresh-id) "self" (self-type k)]
        t [(fresh-id) "t" NatT]
        t2 [(fresh-id) "t2" NatT]
        ys (mapv (fn [i] [(fresh-id) (str "y" i) V]) (range 1 (inc k)))
        yv (mapv (comp e/fvar first) ys)
        hyp (pi (into [t2] ys)
                (arrows [(inv-app env templates yv)
                         (nat-lt (mu-app mu (e/fvar (first t2)) yv) (mu-app mu (e/fvar (first t)) (:args tm)))]
                        (q-app grp (apply e/app* (e/fvar (first self)) (e/fvar (first t2)) yv))))
        h [(fresh-id) "hrec" hyp]]
    (pi (concat ctx vars gbinders [self t h])
        (q-app grp (apply e/app* F (e/fvar (first self)) (e/fvar (first t)) (:args tm))))))

(defn- close-call
  "Close the goal `ps` (alone), a recursive call `Q (self t' y…)`, by `hrec`: `y…` in the
   invariant by a template, the measure decrease by simp and omega. Returns the solved state,
   ::no-template when no template matches `y…`, ::measure when the decrease is not shown, or nil."
  [ps]
  (when-let [ps2 (attempt ps '(apply hrec))]
    (let [[ig mg] (:goals ps2)]
      (when (and ig mg)
        (if-let [ps3 (attempt (assoc ps2 :goals [ig mg]) '(clj_model_inv))]
          (let [ps4 (or (attempt ps3 (list 'simp [(symbol "clj_model")])) ps3)]
            (if (empty? (:goals ps4)) ps4 (or (attempt ps4 '(omega)) ::measure)))
          ::no-template)))))

(def ^:private unsettled
  "Heads that leave a recursive call's argument undetermined (a branch on unknown data): such an
   argument is no template; the step case-splits the template's lists instead."
  #{"Bool.rec" "ite" "dite" "Option.bind" "Option.rec"})

(defn- settled?
  "Is `x` free of `unsettled` heads and matchers?"
  [x]
  (let [found (volatile! false)
        seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (or @found (.containsKey seen x))
                (.put seen x true)
                (case (e/tag x)
                  :const (let [n (name/->string (e/const-name x))]
                           (when (or (unsettled n) (re-find #"\.(match_\d+|casesOn|rec)$" n)
                                     ;; a model op other than a constructor or an encoder is stuck
                                     ;; on unknown data (`CljM.tl (encListC xs)`)
                                     (and (str/starts-with? n "CljM.") (not (str/starts-with? n "CljM.V."))
                                          (not (re-find #"^CljM\.enc" n))
                                          (not (#{"CljM.V" "CljM.lchain"} n))))
                             (vreset! found true)))
                  :app (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  nil)))]
      (walk x))
    (not @found)))

(defn- split-and-simp
  "Repeatedly split `if`s on each goal and simplify only the newly produced branches with
   `[clj_model -hrec]`: `hrec` carries all template disjuncts and is never used by `simp_all`,
   and already-finished sibling goals need not be re-simplified when another goal splits."
  [ps simp-tac]
  (loop [ps ps todo (vec (:goals ps)) done []]
    (if-let [gid (first todo)]
      (if-let [ps2 (attempt (assoc ps :goals [gid]) '(split_ifs))]
        (let [ps3 (run ps2 (list 'all_goals (list 'try simp-tac)))]
          (recur ps3 (into (vec (:goals ps3)) (rest todo)) done))
        (recur ps (rest todo) (conj done gid)))
      (assoc ps :goals done))))

(defn- step-goals
  "The goals of the step from template `tm` after the tactic script: `split?` case-splits its
   List variables first. Returns [ps goal]."
  [env grp mu templates tm unfold split?]
  (let [goal (step-statement env grp mu templates tm)
        names (mapv #(str "a" %) (range (count (:vars tm))))
        gnames (mapv #(symbol (str "g" %)) (range (count (:guards tm))))
        [ps _] (tp/start-proof env goal)
        ps (let [ns (into (mapv second (:ctx grp)) names)]
             (if (seq ns) (basic/intros ps ns) ps))
        ps (if split?
             (reduce (fn [ps [[_ _ t] n]]
                       (if (list-type? t) (or (attempt ps (list 'all_goals (list 'cases (symbol n)))) ps) ps))
                     ps (map vector (:vars tm) names))
             ps)
        ps (run ps (list 'all_goals (list* 'intro (concat gnames '[self t hrec]))))
        s (symbol "clj_model")
        ps (run ps (list 'all_goals (list 'try (list 'simp (conj (vec unfold) s)))))
        simp-args (if (seq (:guards tm)) [s 'List.length '-hrec] [s '-hrec])
        ps (split-and-simp ps (list 'simp_all simp-args))]
    [ps goal]))

(defn- ctx-to-goal-map [g ctx]
  (into {} (keep (fn [[id n _]] (when-let [l (local-id g n)] [id (e/fvar l)])) ctx)))

(defn- from-step-ctx
  "`x`, an expression in step goal `g`, with the step's locals of the group's context `ctx`
   replaced by the context's own fvars in one pass."
  [g ctx x]
  (subst/apply (into {} (keep (fn [[id n _]] (when-let [l (local-id g n)] [l (e/fvar id)])) ctx)) x))

(defn- to-step-ctx
  "`x` (in template `tm` under group `grp`) mapped into step goal `g`'s locals, or nil when
   some fvar of `x` is no longer in `g` (e.g. a case-split List variable)."
  [g grp tm x]
  (let [m (into (ctx-to-goal-map g (:ctx grp))
                (keep-indexed (fn [i [id _ _]] (when-let [l (local-id g (str "a" i))] [id (e/fvar l)])) (:vars tm)))
        fs (fvars-in x)]
    (when (every? m fs) (subst/apply m x))))

(defn- q-app-in-goal
  "`Q (call-expr)` with the group's context fvars mapped into step goal `g`'s locals."
  [g grp call-expr]
  (subst/apply (assoc (ctx-to-goal-map g (:ctx grp)) (:r-id grp) call-expr) (:q-body grp)))

(defn- arg-matches-in-goal?
  "Does template `tm`'s i-th argument already match `call-arg` in step goal `g` (including
   `Int.ofNat` matching for Nat variables)?"
  [ps g grp tm i call-arg]
  (let [pat (nth (:args tm) i)
        pat-g (to-step-ctx g grp {:vars [] :args []} pat)]
    (if pat-g
      (= pat-g call-arg)
      (let [ids (mapv first (:vars tm))
            abs-pat (e/abstract-many (subst/apply (ctx-to-goal-map g (:ctx grp)) pat) ids)
            used (set (fvars-in pat))
            used-idxs (keep-indexed (fn [idx id] (when (used id) (- (dec (count ids)) idx))) ids)]
        (when-let [s (match-pattern abs-pat call-arg)]
          (when (every? #(contains? s %) used-idxs)
            (let [ws (mapv #(get s (- (dec (count ids)) %) (e/lit-nat 0)) (range (count ids)))]
              (some? (prove-eq-v ps g call-arg (e/instantiate abs-pat ws))))))))))

(defn- probe-vlong-arg [ps g grp tm i carg]
  (when-let [[to-e] (const-app? carg "CljM.V.vlong" 1)]
    (when-let [[from-e] (const-app? (nth (:args tm) i) "CljM.V.vlong" 1)]
      (when-let [from-g (to-step-ctx g grp tm from-e)]
        (when (not= from-g to-e)
          (let [nondec? (some? (prove-prop ps g (rgen/int-le from-g to-e)))
                noninc? (some? (prove-prop ps g (rgen/int-le to-e from-g)))
                nonneg? (some? (prove-prop ps g (rgen/int-le rgen/int-zero to-e)))
                plus1? (and nondec? (some? (prove-prop ps g (rgen/int-eq to-e (rgen/int-add from-g rgen/int-one)))))
                minus1? (and noninc? (some? (prove-prop ps g (rgen/int-eq to-e (rgen/int-sub from-g rgen/int-one)))))]
            [i {:nondec? nondec? :noninc? noninc? :nonneg? nonneg?
                :plus1? plus1? :minus1? minus1? :from-g from-g :to-e to-e}]))))))

(defn- probe-pair-rels [ps g vlong-probes]
  (let [vpos (vec (sort (keys vlong-probes)))]
    (when (>= (count vpos) 2)
      (into {}
            (for [a (range (count vpos))
                  b (range (inc a) (count vpos))
                  :let [i (nth vpos a) j (nth vpos b)
                        {fi :from-g ti :to-e} (get vlong-probes i)
                        {fj :from-g tj :to-e} (get vlong-probes j)
                        sum? (some? (prove-prop ps g (rgen/int-eq (rgen/int-add ti tj) (rgen/int-add fi fj))))
                        diff? (some? (prove-prop ps g (rgen/int-eq (rgen/int-sub tj ti) (rgen/int-sub fj fi))))
                        rels (cond-> #{} sum? (conj :sum) diff? (conj :diff))]
                  :when (seq rels)]
              [[i j] rels])))))

(defn- probe-step-call
  "Lightweight probes on a `::no-template` recursive call `call` from template `tm` in goal `g`."
  [ps g grp tm call]
  (let [cargs (vec (rest call))
        vlong-probes (into {} (keep-indexed #(probe-vlong-arg ps g grp tm %1 %2) cargs))
        matched (into #{} (keep-indexed (fn [i carg] (when (arg-matches-in-goal? ps g grp tm i carg) i)) cargs))]
    {:vlong (update-vals vlong-probes #(dissoc % :from-g :to-e))
     :matched matched
     :pair-rel (probe-pair-rels ps g vlong-probes)}))

(defn- close-goal
  "Goal `gid` of `ps` by the recursive call it holds: [:closed ps'], [:measure],
   [:new {:tm :from-tm :probe}] or [:failed]."
  [grp tm probe? ps gid]
  (let [g (first (tp/goals (assoc ps :goals [gid])))
        self-id (local-id g "self")
        call (when self-id (self-call (:type g) self-id (:k grp)))
        ;; only a call in the position Q reads; `apply` on anything else would fall back to
        ;; normalizing the goal deeply, which diverges on the model's literal bounds
        tail? (and call (= (:type g) (q-app-in-goal g grp (apply e/app* (e/fvar self-id) call))))
        closed (cond tail? (on-goal ps gid close-call)
                     ;; no call left: a branch the hypotheses rule out, which omega shows
                     (nil? call) (on-goal ps gid #(attempt % '(omega))))]
    (cond
      (and (nil? call) closed) [:closed closed]
      (or (nil? call) (nil? closed)) [:failed (:type g)]
      (= ::measure closed) [:measure (:type g)]
      (= ::no-template closed)
      (if (every? settled? (rest call))
        (let [ntm (template (:lctx g) (:ctx grp) (mapv #(from-step-ctx g (:ctx grp) %) (rest call)))]
          [:new {:tm ntm :from-tm tm :probe (when probe? (probe-step-call ps g grp tm call))}])
        [:failed (:type g)])
      :else [:closed closed])))

(defn- step-attempt
  "One attempt at the step from template `tm` (`st`: env, grp, mu, templates, cname, unfold,
   probe?): `split?` case-splits its List variables first. Returns {:proved {:ps :cname :goal}
   :split?} without kernel-checking yet (callers check all steps once the round closes)."
  [{:keys [env grp mu templates cname unfold probe?]} tm split?]
  (let [[ps goal] (step-goals env grp mu templates tm unfold split?)
        [ps {:keys [failed new measure]}]
        (reduce (fn [[ps acc] gid]
                  (let [[k x] (close-goal grp tm probe? ps gid)]
                    (if (= :closed k) [x acc] [ps (update acc k conj x)])))
                [ps {:failed [] :new [] :measure []}]
                (vec (:goals ps)))]
    (cond
      (seq failed) {:failed failed :split? split?}
      (seq new) {:new new :split? split?}
      (seq measure) {:measure measure :split? split?}
      :else {:proved {:ps ps :cname cname :goal goal} :split? split?})))

(defn- prove-step
  "Prove the step from template `tm` (`st`: env, grp, mu, templates, cname, unfold, probe?).
   Returns {:proved … :split?} on success, {:new [entry …] :split?} when recursive calls
   leave the templates, {:measure [goal …]} when only the measure fails, or {:failed [goal …]}."
  [st tm forced-split?]
  (let [lists? (some #(list-type? (nth % 2)) (:vars tm))]
    (if (and forced-split? lists?)
      (step-attempt st tm true)
      (let [r (step-attempt st tm false)]
        (cond
          (and (:failed r) lists?) (step-attempt st tm true)
          ;; a call on the tail of a list the step found non-empty (`(next s)` past
          ;; `(<= (count s) 1)`) would add a template that forgets it, and the step from that
          ;; template meets the empty tail. Split, the call's argument keeps the cons shape
          ;; (it matches the template it came from, or adds one that still says non-empty).
          (and (:new r) lists?) (let [r2 (step-attempt st tm true)]
                                  (if (or (:proved r2) (:new r2) (:measure r2)) r2 r))
          :else r)))))

(defn- glue-statement
  "∀ c… self t x…, I x… → (∀ t' y…, I y… → μ t' y… < μ t x… → Q (self t' y…)) → Q (F self t x…):
   the `step` premise of CljM.fix<k>.induct."
  [env {:keys [k F ctx] :as grp} mu templates]
  (let [self [(fresh-id) "self" (self-type k)]
        t [(fresh-id) "t" NatT]
        xs (mapv (fn [i] [(fresh-id) (str "x" i) V]) (range 1 (inc k)))
        xv (mapv (comp e/fvar first) xs)
        t2 [(fresh-id) "t2" NatT]
        ys (mapv (fn [i] [(fresh-id) (str "y" i) V]) (range 1 (inc k)))
        yv (mapv (comp e/fvar first) ys)
        hyp (pi (into [t2] ys)
                (arrows [(inv-app env templates yv)
                         (nat-lt (mu-app mu (e/fvar (first t2)) yv) (mu-app mu (e/fvar (first t)) xv))]
                        (q-app grp (apply e/app* (e/fvar (first self)) (e/fvar (first t2)) yv))))]
    (pi (concat ctx [self t] xs)
        (arrows [(inv-app env templates xv) hyp]
                (q-app grp (apply e/app* F (e/fvar (first self)) (e/fvar (first t)) xv))))))

(defn- prove-glue
  "Prove the step premise from the per-template steps `step-names`: destructure the invariant
   (one alternative per template, its equations substituted and guards bound) and apply that
   template's step."
  [env {:keys [k] :as grp} mu templates step-names cname]
  (let [goal (glue-statement env grp mu templates)
        xs (mapv #(symbol (str "x" %)) (range 1 (inc k)))
        pats (map-indexed (fn [j tm]
                            (let [vs (mapv #(symbol (str "a" j "_" %)) (range (count (:vars tm))))
                                  gs (mapv #(symbol (str "g" j "_" %)) (range (count (:guards tm))))
                                  p (into (into vs (repeat k 'rfl)) gs)]
                              [(into vs gs) (if (= 1 (count p)) (first p) p)]))
                          templates)
        [ps _] (tp/start-proof env goal)
        cs (mapv (comp symbol second) (:ctx grp))
        ps (run ps (list* 'intro (concat cs '[self t] xs '[hI hrec])))
        ps (run ps (list 'rcases 'hI 'with (if (= 1 (count pats)) (second (first pats)) (cons 'or (map second pats)))))
        ps (reduce (fn [ps [[vgs _] sn]] (run ps (list 'exact (concat [(symbol sn)] cs vgs '[self t hrec]))))
                   ps (map vector pats step-names))]
    (finish ps cname goal)))

(defn- rec-statement
  "∀ c… fuel t x…, I x… → μ t x… < fuel → Q (CljM.fix<k> F fuel t x…)."
  [env {:keys [k F ctx] :as grp} mu templates]
  (let [fuel [(fresh-id) "fuel" NatT]
        t [(fresh-id) "t" NatT]
        xs (mapv (fn [i] [(fresh-id) (str "x" i) V]) (range 1 (inc k)))
        xv (mapv (comp e/fvar first) xs)]
    (pi (concat ctx [fuel t] xs)
        (arrows [(inv-app env templates xv) (nat-lt (mu-app mu (e/fvar (first t)) xv) (e/fvar (first fuel)))]
                (q-app grp (apply e/app* (c (str "CljM.fix" k)) F (e/fvar (first fuel)) (e/fvar (first t)) xv))))))

(defn- run-round [round-st cname templates split-keys]
  (reduce (fn [{:keys [proved new measure split-keys]} [j tm]]
            (let [sn (str cname ".step" j)
                  tk (template-key tm)
                  r (prove-step (assoc round-st :cname sn) tm (contains? split-keys tk))
                  split-keys (if (:split? r) (conj split-keys tk) split-keys)]
              (cond
                (:failed r) (reduced r)
                (:new r) {:proved proved :new (into new (:new r)) :measure measure :split-keys split-keys}
                ;; templates only grow, so one goal the measure does not show decreasing rules
                ;; the measure out: stop the round there
                (:measure r) (reduced {:proved proved :new new :measure (into measure (:measure r))
                                       :split-keys split-keys})
                :else {:proved (conj proved (:proved r)) :new new :measure measure :split-keys split-keys})))
          {:proved [] :new [] :measure [] :split-keys split-keys}
          (map-indexed vector templates)))

(defn- next-round-templates [templates entries plan]
  (let [new-tms (mapv #(if plan (rgen/generalize-template fresh-id (:tm %) plan (:from-tm %)) (:tm %)) entries)
        known (set (map template-key templates))
        added (rgen/distinct-templates (remove #(known (template-key %)) new-tms))]
    [new-tms added]))

(defn- prove-steps
  "The steps of every template under measure `mu` (in `cfg`: {:grp :mu :cname :unfold :plan :exact?}),
   discovering templates: {:env :steps :templates} on success, else {:failed …} /
   {:measure … :split-keys …} / {:diverged …} / {:templates :calls}."
  [{:keys [grp mu cname unfold plan exact?]} templates split-keys]
  (let [base-env @state/lean-env
        probe? (and (nil? plan) (not exact?))]
    (loop [templates (vec templates) split-keys split-keys round 0 round0-new nil all-entries []]
      (let [round-st {:env base-env :grp grp :mu mu :templates templates :unfold unfold :probe? probe?}
            res (run-round round-st cname templates split-keys)]
        (cond
          (:failed res)
          (cond-> res
            round0-new (assoc :round0-new round0-new :templates templates :entries all-entries))

          (seq (:measure res))
          {:measure (:measure res) :templates templates :split-keys (:split-keys res)}

          (seq (:new res))
          (let [entries (:new res)
                all-entries (into all-entries entries)
                round0-new (if (zero? round) entries round0-new)
                div (when probe? (rgen/diverging-info templates entries))]
            (if div
              {:diverged div :templates templates :calls (mapv :tm entries)
               :entries all-entries :round0-new round0-new :split-keys (:split-keys res)}
              (let [[new-tms added] (next-round-templates templates entries plan)]
                (if (or (empty? added) (>= round max-rounds))
                  {:templates templates :calls new-tms :entries all-entries
                   :round0-new round0-new :split-keys (:split-keys res)}
                  (recur (into templates added) (:split-keys res) (inc round) round0-new all-entries)))))

          :else
          (let [env (reduce (fn [env {:keys [ps cname goal]}]
                              (finish (assoc ps :env env) cname goal))
                            base-env (:proved res))]
            {:env env :steps (mapv :cname (:proved res)) :templates templates}))))))

(defn- members
  "How many members the group's functional `F` dispatches on: 1 + the largest literal tag of a
   recursive call in its body (and of the entry, `tag0`)."
  [env F tag0]
  (let [body (if (e/const? F) (some-> (env/lookup env (e/const-name F)) env/get-value) F)
        lit (fn [x] (cond (e/lit-nat? x) (e/lit-nat-val x)
                          :else (when-let [[_ v _] (const-app? x "OfNat.ofNat" 3)] (when (e/lit-nat? v) (e/lit-nat-val v)))))
        top (volatile! (or (lit tag0) 0))
        seen (java.util.IdentityHashMap.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (when (e/app? x)
                  (let [[h args] (e/get-app-fn-args x)]
                    (when (and (e/bvar? h) (seq args))
                      (when-let [v (lit (first args))] (vswap! top max v)))))
                (case (e/tag x)
                  :app (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                  :lam (do (walk (e/lam-type x)) (walk (e/lam-body x)))
                  nil)))]
      (when body (walk body)))
    (inc (long @top))))

(defn- ctx-nonneg? [env ctx expr]
  (let [prop (pi ctx (rgen/int-le rgen/int-zero expr))
        [ps _] (tp/start-proof env prop)
        ps (if (seq ctx) (basic/intros ps (mapv second ctx)) ps)]
    (boolean (when-let [ps2 (attempt ps '(omega))] (empty? (:goals ps2))))))

(defn- commit-group! [{:keys [grp induct mu templates steps env cname]}]
  (let [k (:k grp)
        gname (str cname ".step")
        env (prove-glue env grp mu templates steps gname)
        stmt (rec-statement env grp mu templates)
        ctx (:ctx grp)
        proof (lam* ctx (e/app* (c induct) (:F grp) (inv-lam env templates k) (q-lam grp) (mu-lam mu k)
                                (apply e/app* (c gname) (map (comp e/fvar first) ctx))))
        env (env/check-constant env (env/mk-thm (nm cname) [] stmt proof))]
    (reset! state/lean-env env)
    {:name cname :templates templates :measure mu}))

(defn- prove-under-measures
  "The steps of `templates` under the first of `mus` they decrease by, `opts` ({:plan} or
   {:exact? true}) as prove-steps takes it: its success with the measure as :mu, or nil."
  [{:keys [grp mus cname unfold opts]} templates split-keys]
  (loop [mus mus templates templates split-keys split-keys]
    (when-let [mu (first mus)]
      (let [res (prove-steps (assoc opts :grp grp :mu mu :cname cname :unfold unfold) templates split-keys)]
        (cond
          (:env res) (assoc res :mu mu)
          (seq (:measure res)) (recur (rest mus) (:templates res) (:split-keys res))
          :else nil)))))

(defn- try-generalized-plans [{:keys [grp init-templates mus res cname unfold]}]
  (let [env @state/lean-env]
    (some (fn [{:keys [templates split-keys plan]}]
            (let [mus' (if-let [p-cnt (get-in plan [:quot-rel :p-cnt])]
                         (let [pref (filter #(= p-cnt (:pos %)) mus)]
                           (vec (concat pref (remove (set pref) mus))))
                         mus)]
              (prove-under-measures {:grp grp :mus mus' :cname cname :unfold unfold :opts {:plan plan}}
                                    (rgen/apply-plan-to-templates fresh-id templates plan) split-keys)))
          (rgen/candidate-plans #(ctx-nonneg? env (:ctx grp) %) grp init-templates res))))

(defn- prove-exact-fallback
  "When divergence detection cut exact template discovery short and all generalised plans
   failed, resume exact template discovery without divergence cutoffs so finite scalar
   transitions (e.g. `0 → 1 → 1`) still close."
  [{:keys [grp mus res cname unfold]}]
  (when (:diverged res)
    (let [[_ added] (next-round-templates (:templates res) (:entries res) nil)]
      (when (seq added)
        (prove-under-measures {:grp grp :mus mus :cname cname :unfold unfold :opts {:exact? true}}
                              (into (vec (:templates res)) added) (or (:split-keys res) #{}))))))

(defn prove-group!
  "Prove `cname : ∀ fuel t x…, I x… → μ t x… < fuel → Q (CljM.fix<k> F fuel t x…)` for the
   group `grp` ({:k :F :q-body :r-id :tag}) starting from `templates`, adding templates for at
   most `max-rounds` rounds, with the first of `measures` whose decrease every step shows.
   When templates diverge on a scalar accumulator or a fixed counter/list + accumulator needs
   an inductive invariant, tries generalised guarded templates and falls back to exact
   template discovery if generalised plans fail. Adds the theorem and its steps to the
   session env and returns {:name :templates :measure}; throws with the goals no step closes."
  [grp templates cname unfold]
  (let [k (:k grp)
        induct (ensure-induct! k)
        m (members @state/lean-env (:F grp) (:tag grp))
        init-templates (vec templates)]
    (loop [mus (measures k m) templates init-templates split-keys #{} last-res nil]
      (if-let [mu (first mus)]
        (let [res (prove-steps {:grp grp :mu mu :cname cname :unfold unfold} templates split-keys)]
          (cond
            (:env res)
            (commit-group! {:grp grp :induct induct :mu mu :templates (:templates res)
                            :steps (:steps res) :env (:env res) :cname cname})

            (seq (:measure res))
            (recur (rest mus) (:templates res) (:split-keys res) res)

            :else
            (let [ctx {:grp grp :init-templates init-templates :mus mus :res res :cname cname :unfold unfold}]
              (if-let [g (or (try-generalized-plans ctx)
                             (prove-exact-fallback ctx))]
                (commit-group! {:grp grp :induct induct :mu (:mu g) :templates (:templates g)
                                :steps (:steps g) :env (:env g) :cname cname})
                (if-let [dep (and (:failed res) (rdep/prove-dep-group! grp init-templates cname unfold))]
                  dep
                  (if (:failed res)
                    (throw (ex-info (str "clj-model: a recursive call is not closed by the template invariant:\n"
                                         (str/join "\n" (map pr-str (:failed res))))
                                    {:kind :clj-model/recursion-unproved :goals (:failed res)}))
                    (throw (ex-info "clj-model: the recursive calls' arguments do not close under the templates"
                                    {:kind :clj-model/recursion-unproved :templates (:templates res) :calls (:calls res)}))))))))
        (throw (ex-info (str "clj-model: no measure decreases on every recursive call:\n"
                             (str/join "\n" (map pr-str (:measure last-res))))
                        {:kind :clj-model/recursion-unproved :goals (:measure last-res)}))))))

;; ── The conformance goal ────────────────────────────────────────────────────────────────

(defn- context
  "The locals of `lctx` that `q-body` or `F` mentions (but `r-id`), with those their types
   mention and the hypotheses about them (`n < 1000` from the law's `=>`), in the order of
   `lctx`, as binders [id name type]: the law's variables `Q` reads (`(= (f () acc) acc)`) and
   any law parameters (including fn binders) captured inside `F`. The group's theorems are
   stated for every value of them: left free, they would be taken by whatever local of a later
   proof has the same id."
  [lctx q-body F r-id]
  (let [type-fvars #(some-> (get lctx %) :type fvars-in)
        ids (loop [ids #{} todo (concat (remove #{r-id} (fvars-in q-body)) (fvars-in F))]
              (if-let [[id & more] (seq todo)]
                (if (ids id) (recur ids more)
                    (recur (conj ids id) (concat more (type-fvars id))))
                ids))
        hyps (filter (fn [id] (let [fs (type-fvars id)] (and (seq fs) (every? ids fs)))) (keys lctx))
        ids (into ids hyps)]
    (into [] (comp (filter (comp ids key)) (map-indexed (fn [i [id d]] [id (str "ctx" i) (:type d)])))
          (sort-by key lctx))))

(defn- group-of
  "The group goal `g` enters: {:grp {:k :F :q-body :r-id :ctx} :args […]} for its first
   CljM.fix<k> call, `Q` being the goal with that call abstracted; or nil."
  [g]
  (when-let [{:keys [k F tag args expr]} (fix-call (:type g))]
    (let [r-id (fresh-id)
          q-body (match-eqns/replace-subterm (:type g) expr (e/fvar r-id))]
      {:grp {:k k :F F :tag tag :q-body q-body :r-id r-id :ctx (context (:lctx g) q-body F r-id)}
       :args args})))

(defn- group-key [{:keys [k F q-body r-id]}] [k F (e/abstract1 q-body r-id)])

(defn recursive-script
  "The tactics that prove the conformance statement `prop` over `params` of a model entering
   recursive groups: `compute` (the default computation) leaves goals `Q (CljM.fix<k> F e t a…)`;
   each group is proved once (`prove-group!`, theorems `<base>.rec<i>`), and the script applies
   it, then shows the entry's arguments in the invariant (`clj_model_inv`) and `μ a… < e`
   (simp, omega). Throws when a goal enters no group or a group is not proved."
  ([{:keys [params prop compute unfold base]}]
   (let [env (a/env)
         pairs (a/parse-params params)
         goal (:type-ansatz (a/elab-signature env pairs prop))
         [ps _] (tp/start-proof env goal)
         ps (basic/intros ps (mapv (comp str first) pairs))
         ps (reduce run ps compute)
         found (map (fn [g] (assoc (group-of g) :goal g)) (tp/goals ps))
         _ (when-let [bad (seq (remove :grp found))]
             (throw (ex-info (str "clj-model: the default script leaves goals outside a recursive group:\n"
                                  (str/join "\n" (map (comp pr-str :type :goal) bad)))
                             {:kind :clj-model/recursion-unproved :goals (map (comp :type :goal) bad)})))
         groups (reduce (fn [acc {:keys [grp args goal]}]
                          (let [gk (group-key grp)
                                tm (template (:lctx goal) (:ctx grp) args)]
                            (if-let [i (first (keep-indexed (fn [i x] (when (= gk (:key x)) i)) acc))]
                              (update-in acc [i :templates] conj tm)
                              (conj acc {:key gk :grp grp :templates [tm]}))))
                        [] found)
         fresh-name (fn [] (first (remove #(env/lookup @state/lean-env (nm %))
                                          (map #(str base ".rec" %) (range)))))
         proved (mapv (fn [{:keys [grp templates]}]
                        (prove-group! grp (rgen/distinct-templates templates) (fresh-name) unfold))
                      groups)
         key->proved (zipmap (map :key groups) proved)
         goal-proved (mapv #(get key->proved (group-key (:grp %))) found)
         s (symbol "clj_model")
         close-one (fn [{theorem-name :name :keys [dep?]}]
                     (if dep?
                       [(list 'rw [(symbol theorem-name)])
                        (list 'all_goals (list 'try (list 'simp [s])))
                        '(all_goals (try (omega)))]
                       [(list 'apply (symbol theorem-name))
                        '(clj_model_inv)
                        (list 'try (list 'simp [s]))
                        '(try (omega))]))]
     (vec (concat compute
                  (cond
                    (empty? proved) nil
                    (and (= 1 (count proved)) (not (:dep? (first proved))))
                    [(list 'all_goals (list 'try (list 'apply (symbol (:name (first proved))))))
                     '(all_goals (try (clj_model_inv)))
                     (list 'all_goals (list 'try (list 'simp [s])))
                     '(all_goals (try (omega)))]
                    :else
                    (mapcat close-one goal-proved))))))
  ([params prop compute unfold base]
   ;; Compatibility arity for pinned caller `writ.lean.clj-model.boundary/conformance-script`.
   (recursive-script {:params params :prop prop :compute compute :unfold unfold :base base})))
