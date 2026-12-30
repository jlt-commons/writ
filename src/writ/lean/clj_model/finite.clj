(ns writ.lean.clj-model.finite
  "Terms over a few values of finite types alone, decided by evaluating them at each value of
   those (writ-c7d.172).

   A choice of literals in a law's state is k-1 Bool parameters, the value `(if c1 l1 (if c2 l2
   … lk))` (writ.lean.clj-model.laws/choice-cases); inside a set's element it is a value of an
   inductive of its literals (boundary's [:lits ls], `CljM.W…`). clj_model_total followed a
   read of either into each branch, so every condition a law has on a field split the rest of
   the goal on the field's cases, whether the action reads the field or not: Tendermint's
   decision and step fields, five Bool parameters, multiplied every obligation of
   quint_tendermint_msgset by their cases. A term whose free variables occur only in a few
   atoms of finite type (`atoms`: a Bool or literal-choice local, or a field of a local tuple
   that is one) is instead taken whole: its answer is shown at once by evaluation, and a
   condition on it decided by evaluation from the facts of the same kind on the path
   (`decide-proof`), so a field the action leaves alone is carried as the term it is, and the
   law's claim about it before the step decides the same claim after it.

   The proof is the atoms' recursor (`Bool.rec`, `W.rec`) on each and, at each of the closed
   cases, `Eq.refl` where the claim reduces to its value, or the elimination of a fact the
   case falsifies (`CljM.fin_ft`, `CljM.fin_tf`): a decision by kernel reduction, as
   boundary's check-finite-conforms! is, applied to the atoms and facts, the kernel checking
   it with the rest of the proof."
  (:require [writ.kernel.expr :as k]
            [writ.lean.clj-model.total-terms :refer [const V bool-ty btrue bfalse head-name args eqb refl strip-names]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.kernel.tc :as ktc]))

(def max-cases
  "The most cases of its atoms a term may have and still be decided by evaluation."
  64)

(defn- ctors-of
  "The constructors of type ty when it is an inductive all of whose constructors take nothing
   (Bool, a choice of literals), as names; else nil."
  [env ty]
  (when (and (e/const? ty) (empty? (e/const-levels ty)))
    (let [ci (env/lookup env (e/const-name ty))]
      (when (and ci (= :induct (:kind ci)) (seq (:ctors ci))
                 (every? #(not= :forall (e/tag (:type (env/lookup env %)))) (:ctors ci)))
        (vec (:ctors ci))))))

(defn atom-type
  "The type of x when it is an atom candidate: a local without a value, or a component
   (`Prod.fst`/`Prod.snd`) of one; else nil."
  [lctx x]
  (cond
    (e/fvar? x) (let [d (get lctx (e/fvar-id x))]
                  (when (and d (= :local (:tag d)) (nil? (:value d))) (:type d)))
    (#{"Prod.fst" "Prod.snd"} (head-name x))
    (let [[A B p] (args x)]
      (when (and p (atom-type lctx p)) (if (= "Prod.fst" (head-name x)) A B)))))

(defn- cases-count
  "Product of constructor counts across `as`, short-circuiting once it exceeds `max-cases`
   so large atom sets (e.g. 63+ independent Booleans) never overflow 64-bit integers."
  [as]
  (reduce (fn [acc [_ ctors]]
            (let [n (* acc (count ctors))]
              (if (> n max-cases) (reduced n) n)))
          1 as))

(defn atoms
  "[[atom ctors] …], the atoms of x in order: its subterms of a finite type (`ctors-of`) that
   are a local or a component of one; nil when x reads a free variable outside them, has a
   metavariable or no atom, or its atoms have more than `max-cases` cases together."
  [env lctx x]
  (when (and (e/has-fvar-flag x) (not (e/has-mvar? x)))
    (let [found (volatile! [])
          bad (volatile! false)]
      (letfn [(walk [y]
                (when (and (not @bad) (e/has-fvar-flag y))
                  (if-let [cs (when-let [ty (atom-type lctx y)]
                                (when-not (e/has-loose-bvars? y) (ctors-of env ty)))]
                    (when-not (some #(= y (first %)) @found) (vswap! found conj [y cs]))
                    (case (e/tag y)
                      :app (do (walk (e/app-fn y)) (walk (e/app-arg y)))
                      :lam (do (walk (e/lam-type y)) (walk (e/lam-body y)))
                      :forall (do (walk (e/forall-type y)) (walk (e/forall-body y)))
                      :mdata (walk (e/mdata-expr y))
                      :proj (walk (e/proj-struct y))
                      (vreset! bad true)))))]
        (walk x))
      (let [as @found]
        (when (and (not @bad) (seq as) (<= (cases-count as) max-cases))
          as)))))

(defn finite?
  "Is x a term over a few atoms of finite type of lctx alone (`atoms`), with more than the two
   cases of one Bool? A term over one Bool is split as any condition is: its two branches cost
   no more than the kernel's first evaluation of the term (a keyword's comparison, some
   thousands of heartbeats), which ewd840-n's obligations paid for nothing."
  [env lctx x]
  (boolean (some-> (atoms env lctx x) cases-count (> 2))))

(defn- bool-fact
  "[t b] of a hypothesis type `t = b`, b true or false, or nil."
  [ty]
  (when (= "Eq" (head-name ty))
    (let [[α t b] (args ty)]
      (when (and (= bool-ty α) (#{"Bool.true" "Bool.false"} (head-name b)) (empty? (e/get-app-args b)))
        [t b]))))

(def ^:dynamic *proofs*
  "An atom of closed statement -> its proof by cases (or nil, none), in one run of a tactic
   (the env fixed), or nil: the same claim on the same facts meets the walk again on each
   branch of a split above it."
  nil)

(defn run-tc
  "The kernel checker of the run `*proofs*` is bound for, whose reductions it keeps; a new one
   outside a run. For terms with no local of a value: it has no context."
  [env]
  (if-let [c *proofs*]
    (or (::tc @c) (let [tc (ktc/mk-tc env)] (swap! c assoc ::tc tc) tc))
    (ktc/mk-tc env)))

(defn- value
  "The constructor closed term x reduces to, by the kernel's reduction (the meta layer's took
   some thirty times the heartbeats on the model's ops), or nil."
  [tc x]
  (let [w (ktc/whnf tc x)]
    (when (e/const? w) (head-name w))))

(defn closed-value
  "The constructor closed term x (no free variable, no metavariable) reduces to by the
   kernel's reduction, as a name; nil when x is not closed or reduces to no constructor."
  [env x]
  (when-not (or (e/has-fvar-flag x) (e/has-mvar? x))
    (value (run-tc env) x)))

(defn- leaf-proof
  "A proof of closed T, `H1 → … → Hn → t = b`, each Hi `ti = bi`: Eq.refl when t reduces to b,
   else the elimination of the first Hi whose ti reduces to the other Bool; nil when neither."
  [tc T]
  (let [hyps (loop [t T acc []] (if (e/forall? t) (recur (e/forall-body t) (conj acc (e/forall-type t))) acc))
        n (count hyps)
        goal (loop [t T] (if (e/forall? t) (recur (e/forall-body t)) t))
        [_ t b] (args goal)
        body (if (= (value tc t) (head-name b))
               (refl b)
               (first (keep-indexed
                       (fn [i h]
                         (let [[_ ti bi] (args h)
                               v (value tc ti)]
                           (when (and (#{"Bool.true" "Bool.false"} v) (not= v (head-name bi)))
                             (e/app* (const (if (= "Bool.false" v) "CljM.fin_ft" "CljM.fin_tf")) goal (e/bvar (- n 1 i))))))
                       hyps)))]
    (when body
      (reduce (fn [acc h] (e/lam "h" h acc :default)) body (reverse hyps)))))

(defn- cases-proof
  "A proof of T, `∀ a₁ … aₖ, …` over binders of finite types (their constructors `ctorss`)
   and then a closed `leaf-proof` statement: the type's recursor on each binder. nil when a
   case has no proof."
  [tc T ctorss]
  (if (empty? ctorss)
    (leaf-proof tc T)
    (let [ty (e/forall-type T)
          body (e/forall-body T)
          minors (reduce (fn [acc c] (if-let [p (cases-proof tc (e/instantiate1 body (e/const' c [])) (rest ctorss))]
                                       (conj acc p)
                                       (reduced nil)))
                         [] (first ctorss))]
      (when minors
        (e/lam "a" ty
               (apply e/app* (e/const' (name/from-string (str (name/->string (e/const-name ty)) ".rec")) [lvl/zero])
                      (e/lam "a" ty body :default) (concat minors [(e/bvar 0)]))
               :default)))))

(def ^:private fresh
  ;; ids for the atoms while they are abstracted: none is in any context
  (atom 7000000000))

(defn- replace-atoms
  "x with each atom term of subst ([[term id] …]) replaced by the fvar of its id."
  [x subst]
  (k/replace x (fn [y _] (not (e/has-fvar-flag y)))
             (fn [y _] (some (fn [[t id]] (when (= y t) (e/fvar id))) subst))))

(defn- bool-facts-of
  "All `[pf ty [t b]]` from hypothesis `pf : ty`, unpacking nested `And`s via `And.left` /
   `And.right` so conjunctions produced by `simp` (e.g. `b1 = true ∧ b2 = true ∧ b3 = true`)
   are available as individual finite-atom facts."
  [pf ty]
  (if (= "And" (head-name ty))
    (let [[a b] (args ty)]
      (concat (bool-facts-of (e/app* (const "And.left") a b pf) a)
              (bool-facts-of (e/app* (const "And.right") a b pf) b)))
    (when-let [bf (bool-fact ty)]
      [[pf ty bf]])))

(defn- lctx-bool-facts [lctx]
  (mapcat (fn [[id d]]
            (when (= :local (:tag d))
              (bool-facts-of (e/fvar id) (:type d))))
          lctx))

(defn- facts-for
  "The hypotheses of lctx `t = true`/`t = false` (including conjuncts of `And` hypotheses)
   over atoms among as and a few of their own (`max-cases` together), as [[pf type] …], and
   the atoms they and as read."
  [env lctx as]
  (reduce (fn [[hs as :as acc] [pf ty [t _]]]
            (let [fa (atoms env lctx t)
                  known (set (map first as))
                  as2 (into as (remove #(known (first %)) fa))]
              (if (and fa (some #(known (first %)) fa) (<= (cases-count as2) max-cases))
                [(conj hs [pf ty]) as2]
                acc)))
          [[] (vec as)] (lctx-bool-facts lctx)))

(defn facts?
  "Has lctx a hypothesis `t = true`/`t = false` over the atoms of x (`facts-for`)?"
  [env lctx x]
  (boolean (some->> (atoms env lctx x) (facts-for env lctx) first seq)))

(defn- closed-proof
  "cases-proof of T, kept in `*proofs*` (keyed up to alpha-equivalence) with the one kernel
   checker of the run, whose reductions of the closed cases it keeps too."
  [env T ctorss]
  (if-let [c *proofs*]
    (let [k [(strip-names T) ctorss]
          hit (find @c k)]
      (if hit
        (val hit)
        (let [pf (cases-proof (run-tc env) T ctorss)]
          (swap! c assoc k pf)
          pf)))
    (cases-proof (run-tc env) T ctorss)))

(defn decide-proof
  "A proof that Bool x is b (Bool.true or Bool.false), x over a few atoms of finite type of
   lctx (`atoms`), from the hypotheses `t = true`/`t = false` over them, by evaluation at each
   value of the atoms; nil when some value of them the facts allow makes x the other."
  [env lctx x b]
  (when-let [as (atoms env lctx x)]
    (let [[hs as] (facts-for env lctx as)
          subst (mapv (fn [[t _]] [t (swap! fresh inc)]) as)
          T0 (reduce (fn [acc [_ ty]] (e/forall' "h" ty acc :default)) (eqb x b) (reverse hs))
          T1 (e/abstract-many (replace-atoms T0 subst) (map second subst))]
      (when-not (e/has-fvar-flag T1)
        (let [T (reduce (fn [acc [t _]] (e/forall' "a" (atom-type lctx t) acc :default)) T1 (reverse as))]
          (when-let [pf (closed-proof env T (map second as))]
            (apply e/app* pf (concat (map first as) (map first hs)))))))))

(defn answers-proof
  "A proof that `Option.isSome m = true`, m an optional answer over a few atoms of finite
   type of lctx, by evaluation; nil when some value of them leaves m without an answer."
  [env lctx α m]
  (decide-proof env lctx (e/app* (const "Option.isSome" [lvl/zero]) α m) btrue))

(defn default-of
  "A value of type α for `Option.getD`, for the types an answer over atoms has: a model value,
   a Bool, an optional one; nil otherwise."
  [α]
  (case (head-name α)
    "CljM.V" (const "CljM.V.vnil")
    "Bool" (const "Bool.false")
    "Option" (when (= 1 (count (args α))) (e/app (const "Option.none" [lvl/zero]) (first (args α))))
    nil))

;; ── What clj_model_total asks ───────────────────────────────────────────────────────────

(defn decided
  "[:t proof] or [:f proof] that Bool c is true or false, c over a few atoms with facts on
   them in lctx (`facts?`); nil when c is no such term, there are no such facts (a condition
   true or false at every value is rare, and evaluating it cost ewd840-n's obligations more
   than it saved), or they decide it neither way (it is then split as any other condition:
   splitting it whole cost ewd840-n's obligations up to a tenth more heartbeats)."
  [env lctx c]
  (when (and (finite? env lctx c) (facts? env lctx c))
    (or (some->> (decide-proof env lctx c btrue) (vector :t))
        (some->> (decide-proof env lctx c bfalse) (vector :f)))))

(defn answers
  "[d proof]: a default d of α and a proof that `Option.isSome m = true`, m an optional answer
   over a few atoms (`finite?`) that answers at each of their values; else nil."
  [env lctx α m]
  (when-let [d (when (finite? env lctx m) (default-of α))]
    (when-let [h (answers-proof env lctx α m)]
      [d h])))

(defn goal-proof
  "A proof of goal type `x = true`, x over a few atoms (`finite?`) that the facts make true;
   else nil."
  [env lctx type]
  (let [[α x b] (when (= "Eq" (head-name type)) (args type))]
    (when (and (= bool-ty α) (= btrue b) (finite? env lctx x))
      (decide-proof env lctx x btrue))))

(defn- refute-closed-fact [env goal-ty all-facts]
  (some (fn [[pf _ [t b]]]
          (when-not (or (e/has-fvar-flag t) (e/has-mvar? t))
            (let [v (closed-value env t)]
              (when (and (#{"Bool.true" "Bool.false"} v) (not= v (head-name b)))
                (e/app* (const (if (= "Bool.false" v) "CljM.fin_ft" "CljM.fin_tf"))
                        goal-ty pf)))))
        all-facts))

(defn- refute-groups [facts]
  (let [by-single (group-by #(ffirst (nth % 2)) (filter #(= 1 (count (nth % 2))) facts))
        atom-sets (mapv #(set (map first (nth % 2))) facts)
        comp-groups (map-indexed
                     (fn [i f]
                       (let [ai (nth atom-sets i)]
                         (first (reduce (fn [[hs as] [j fj]]
                                          (let [as2 (when (and (not= i j) (some ai (nth atom-sets j)))
                                                      (vec (distinct (concat as (nth fj 2)))))]
                                            (if (and as2 (<= (cases-count as2) max-cases))
                                              [(conj hs fj) as2]
                                              [hs as])))
                                        [[f] (vec (nth f 2))]
                                        (map-indexed vector facts)))))
                     facts)
        all-as (when (> (count facts) 1) (vec (distinct (mapcat #(nth % 2) facts))))]
    (distinct (concat (map vector facts)
                      (vals by-single)
                      comp-groups
                      (when (and all-as (<= (cases-count all-as) max-cases)) [facts])))))

(defn- refute-finite-group [env lctx goal-ty grp]
  (when (seq grp)
    (let [as (vec (distinct (mapcat #(nth % 2) grp)))
          subst (mapv (fn [[t _]] [t (swap! fresh inc)]) as)
          T0 (reduce (fn [acc [_ ty _]] (e/forall' "h" ty acc :default)) (eqb bfalse btrue) (reverse grp))
          T1 (e/abstract-many (replace-atoms T0 subst) (map second subst))]
      (when-not (e/has-fvar-flag T1)
        (let [T (reduce (fn [acc [t _]] (e/forall' "a" (atom-type lctx t) acc :default)) T1 (reverse as))]
          (when-let [pf (closed-proof env T (map second as))]
            (e/app* (const "CljM.fin_ft") goal-ty
                    (apply e/app* pf (concat (map first as) (map first grp))))))))))

(defn refute-proof
  "A proof of `goal-ty` when a closed Bool hypothesis (or conjunct of an `And` hypothesis)
   in `lctx` reduces to the other Bool, or hypotheses `ti = bi` over a few finite atoms
   contradict one another at every value of those atoms (`CljM.fin_ft` / `CljM.fin_tf`);
   nil otherwise."
  [env lctx goal-ty]
  (let [all-facts (lctx-bool-facts lctx)]
    (or (refute-closed-fact env goal-ty all-facts)
        (let [facts (keep (fn [[pf ty [t _]]]
                            (when-let [as (atoms env lctx t)]
                              [pf ty as]))
                          all-facts)]
          (some #(refute-finite-group env lctx goal-ty %) (refute-groups facts))))))

(def ^:private all-truthy-k
  ;; every?'s continuation of its unordered branch (colls: CljM.every), `some (vbool (allTruthy rs))`
  (e/app* (const "Option.some" [lvl/zero]) V (e/app (const "CljM.V.vbool") (e/app (const "CljM.allTruthy") (e/bvar 0)))))

(defn- unordered-coll? [env v]
  (let [v (if (and (= "Option.getD" (head-name v)) (= "Option.some" (head-name (second (args v)))))
            (last (args (second (args v))))
            v)
        hn (head-name v)]
    (or (#{"CljM.V.vset" "CljM.V.vumap"} hn)
        (boolean
         (when (and hn (.startsWith ^String hn "CljM.wenc_"))
           (when-let [ci (env/lookup env (name/from-string hn))]
             (when (env/def? ci)
               (let [body (loop [x (:value ci)] (if (e/lam? x) (recur (e/lam-body x)) x))]
                 (#{"CljM.V.vset" "CljM.V.vumap"} (head-name body))))))))))

(defn unordered-every
  "[β f it g] when `P (Bool.rec a b c)` is the `if` of an every? over v on its order (colls:
   CljM.every), c `CljM.ord v`, a the unordered branch `bind (bind (mapC f it) k) g`, b the
   ordered `bind (everyC f it) g`, v a hash set or hash map (an ordered collection's every?
   is followed in order, as its lemmas read it), and P false of none: where the map answers
   the two branches agree (`CljM.ans_cond_everyC`). Else nil."
  [env P a b c]
  (when (and (= "CljM.ord" (head-name c))
             (unordered-coll? env (first (args c)))
             (= "Option.bind" (head-name a)) (= "Option.bind" (head-name b)))
    (let [[_ β m1 g] (args a)
          [_ β2 m2 g2] (args b)]
      (when (and (= β β2) (= g g2) (= "CljM.everyC" (head-name m2)) (= "Option.bind" (head-name m1)))
        (let [[f it] (args m2)
              [_ _ mm k] (args m1)]
          (when (and (= mm (e/app* (const "CljM.mapC") f it))
                     (e/lam? k) (= V (e/lam-type k)) (= all-truthy-k (e/lam-body k))
                     (= "Bool.false" (closed-value env (e/app P (e/app (const "Option.none" [lvl/zero]) β)))))
            [β f it g]))))))
