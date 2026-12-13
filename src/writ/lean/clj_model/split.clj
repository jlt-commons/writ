(ns writ.lean.clj-model.split
  "A conformance statement `∀ ps, lhs = true` over Bool and Int parameters, proved by
  reduction and case splits on what blocks it, the kernel checking the whole term.

  The left side is put in weak head normal form, a decision about a parameter
  (`Decidable.decide p inst`, p reading one) left folded.  If that is `true` the leaf is
  `Eq.refl true` (the kernel reduces the left side to check it, as `decide` leaves a
  closed Bool equation to the kernel).  Else the term is stuck, and the major premise that
  blocks it is found (`expose`):
  - a Bool parameter `c`: `Bool.casesOn (motive := fun c => r[c] = true) c P_false P_true`,
    each branch the same search on `r` with `c` a constructor (check-finite-conforms!'s
    proof, taken one blocking parameter at a time, so only the cases the model reads are
    split);
  - a decision: reduced in place when the parameters in it do not decide it (a count of a
    list whose elements hold them); else a Bool parameter it reads is split; else, over the
    Int parameters, its Int operands are reduced to numerals where they have one, and its
    Bool generalised, `Bool.casesOn (motive := fun b => decide p inst = b → r[b] = true)
    (decide p inst) (fun h => P_false) (fun h => P_true) rfl` (Lean's `generalize h :
    decide p = b` then `cases b`), each branch keeping `h`.  Met again in that branch it is
    rewritten by its `h` (`h ▸`), not split again.
  A leaf where the left side is `false` is closed by `False.elim` of omega's proof that
  the branch's facts (`of_decide_eq_true h : p`, `of_decide_eq_false h : ¬p`) are
  contradictory: only that linear arithmetic is left to a tactic.  Anything else blocking
  (a match on an Int, a decision omega cannot refute) throws, and the script is left to
  try.

  Reduction is writ.lean.reduce's whnf (Lean's whnf at default transparency) with a cache
  for the search (Lean's whnfCache); nothing here is trusted: the term goes to the kernel
  (writ.kernel.tc via env/check-constant)."
  (:require [writ.kernel.expr :as k]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]))

(defn- nm [s] (name/from-string s))
(defn- const
  ([s] (e/const' (nm s) []))
  ([s lvls] (e/const' (nm s) lvls)))

(def ^:private one (lvl/succ lvl/zero))
(def ^:private bool-ty (const "Bool"))
(def ^:private btrue (const "Bool.true"))
(def ^:private bfalse (const "Bool.false"))
(def ^:private decide-name (nm "Decidable.decide"))

(defn- eq-bool [a b] (e/app* (const "Eq" [one]) bool-ty a b))
(defn- refl-bool [a] (e/app* (const "Eq.refl" [one]) bool-ty a))

(def ^:private fresh
  "Ids of the locals the search opens (above the ids lemma patterns and proof.clj use)."
  (atom 7000000000))

(defn- new-id [] (swap! fresh inc))

(def max-nodes
  "The most branches one statement may take before the search gives up."
  4096)

(defn- decide-app?
  "Is x `@Decidable.decide p inst`?"
  [x]
  (let [[h args] (e/get-app-fn-args x)]
    (and (e/const? h) (= decide-name (e/const-name h)) (= 2 (count args)))))

(defn- fvar-ids
  "The ids of the free variables of x."
  [x]
  (let [ids (volatile! #{})]
    (k/replace x (fn [y _] (not (e/has-fvar-flag y)))
               (fn [y _] (when (e/fvar? y) (vswap! ids conj (e/fvar-id y)) y)))
    @ids))

(defn- replace-term
  "x with every occurrence of the term `t`, which has no loose bound variable, replaced by
  `v`; a part with no free variable is skipped when t has one."
  [x t v]
  (let [open? (e/has-fvar-flag t)]
    (k/replace x (fn [y _] (and open? (not (e/has-fvar-flag y)))) (fn [y _] (when (= y t) v)))))

(defn- open-decision?
  "Is x a decision about a free variable (a parameter)?  The search splits it; a closed one
  the whnf reduces where it is."
  [x]
  (and (decide-app? x) (e/has-fvar-flag x)))

(defn- whnf
  "x's whnf, decisions about the parameters left folded."
  [{:keys [env lctx cache]} x]
  (red/whnf env x lctx {:keep-folded? open-decision? :cache cache}))

(defn- whnf-full
  "x's whnf."
  [{:keys [env lctx full-cache]} x]
  (red/whnf env x lctx {:cache full-cache}))

(defn- expose
  "[x' b]: the stuck whnf `x` with the major premise that keeps it from reducing put in
  whnf, down to the term `b` that blocks it (a free variable or a decision when the search
  can split it), x' defeq x and holding b.  The whnf reduces a stuck recursor's
  major only to test it, so the blocking term is not in x until it is put back."
  [{:keys [env] :as st} x]
  (let [[h args] (e/get-app-fn-args x)]
    (cond
      (or (e/fvar? x) (decide-app? x)) [x x]
      (e/proj? x) (let [[s' b] (expose st (whnf st (e/proj-struct x)))]
                    [(e/proj (e/proj-type-name x) (e/proj-idx x) s') b])
      (e/proj? h) (let [[h' b] (expose st h)]
                    [(apply e/app* h' args) b])
      (e/const? h)
      (let [ci (env/lookup env (e/const-name h))
            i (when (and ci (env/recursor? ci))
                (+ (:num-params ci) (:num-motives ci) (:num-minors ci) (:num-indices ci)))]
        (if (and i (< i (count args)))
          (let [[m' b] (expose st (whnf st (nth args i)))]
            [(apply e/app* h (assoc (vec args) i m')) b])
          [x x]))
      :else [x x])))

(defn- numeral
  "The Nat a whnf'd Nat term `x` is, when it reduces to a literal: `Nat.succ` chains folded."
  [st x]
  (let [x (whnf-full st x)]
    (cond (e/lit-nat? x) (e/lit-nat-val x)
          (= (const "Nat.zero") x) 0
          :else (let [[h args] (e/get-app-fn-args x)]
                  (when (and (= (const "Nat.succ") h) (= 1 (count args)))
                    (some-> (numeral st (first args)) inc))))))

(def ^:private int-ops
  "Int arithmetic omega reads, by the arguments that are Ints."
  {(nm "HAdd.hAdd") [4 5] (nm "HSub.hSub") [4 5] (nm "HMul.hMul") [4 5] (nm "Neg.neg") [2]
   (nm "Int.add") [0 1] (nm "Int.sub") [0 1] (nm "Int.mul") [0 1] (nm "Int.neg") [0]})

(defn- int-normal
  "Int term x with each part that is no parameter and no arithmetic omega reads reduced to
  its numeral where it has one (`Int.ofNat (CljM.clen …)` of a list whose length the
  parameters do not change, `Int.ofNat 2`): defeq x, and one fact the same however the
  model spelled it."
  [st x]
  (let [[h args] (e/get-app-fn-args x)]
    (cond
      (e/fvar? x) x
      (and (e/const? h) (int-ops (e/const-name h)))
      (apply e/app* h (reduce (fn [as i] (if (< i (count as)) (update as i #(int-normal st %)) as))
                              (vec args) (int-ops (e/const-name h))))
      :else
      (let [w (whnf-full st x)
            [wh wargs] (e/get-app-fn-args w)]
        (cond (and (= (const "Int.ofNat") wh) (= 1 (count wargs)))
              (if-let [n (numeral st (first wargs))] (e/app wh (e/lit-nat n)) x)
              (and (= (const "Int.negSucc") wh) (= 1 (count wargs)))
              (if-let [n (numeral st (first wargs))] (e/app wh (e/lit-nat n)) x)
              :else x)))))

(def ^:private comparisons
  "Decidable Int comparisons, by their instances: `decide (Int.le a b) (Int.decLe a b)`."
  #{(nm "Int.decLe") (nm "Int.decLt") (nm "Int.decEq")})

(defn- decision-normal
  "The decision d with the operands of an Int comparison in `int-normal` form: defeq d."
  [st d]
  (let [[_ [_ inst]] (e/get-app-fn-args d)
        [ih iargs] (e/get-app-fn-args inst)]
    (if (and (e/const? ih) (comparisons (e/const-name ih)) (= 2 (count iargs)))
      (reduce (fn [d a] (let [a' (int-normal st a)] (if (= a a') d (replace-term d a a'))))
              d iargs)
      d)))

(declare prove)

(defn- abstract-lam
  "`fun (n : ty) => body`, the local `id` abstracted."
  [n ty body id]
  (e/lam n ty (e/abstract1 body id) :default))

(defn- split-bool
  "Bool.casesOn on the Bool parameter local `c` that blocks `r`."
  [st r c]
  (let [motive (e/lam (nm "c") bool-ty (e/abstract1 (eq-bool r btrue) (e/fvar-id c)) :default)
        at (fn [v] (prove st (e/instantiate1 (e/abstract1 r (e/fvar-id c)) v)))]
    (e/app* (const "Bool.casesOn" [lvl/zero]) motive c (at bfalse) (at btrue))))

(defn- split-decision
  "The decision `d` that blocks `r` generalised and split, each branch keeping the fact."
  [st r d]
  (let [b (new-id)
        bv (e/fvar b)
        r-b (replace-term r d bv)
        motive (e/lam (nm "b") bool-ty
                      (e/abstract1 (e/arrow (eq-bool d bv) (eq-bool r-b btrue)) b) :default)
        branch (fn [v]
                 (let [h (new-id)
                       ty (eq-bool d v)
                       st (-> st
                              (update :lctx red/lctx-add-local h (nm "h") ty)
                              (update :facts conj [h d v]))]
                   (abstract-lam (nm "h") ty (prove st (replace-term r d v)) h)))]
    (e/app (e/app* (const "Bool.casesOn" [lvl/zero]) motive d (branch bfalse) (branch btrue))
           (refl-bool d))))

(def ^:private spellings
  "`Int.le a b` is `a ≤ b` and `Int.lt a b` is `a < b` by unfolding their instances
  (proof/spelling-lemmas, `Eq.refl`); omega reads only the latter."
  {(nm "Int.le") ["LE.le" "Int.instLEInt"]
   (nm "Int.lt") ["LT.lt" "Int.instLTInt"]})

(defn- omega-spelling
  "p with each `Int.le a b` and `Int.lt a b` spelled as the comparison omega reads; defeq p."
  [p]
  (k/replace p (fn [_ _] false)
             (fn [y _]
               (let [[h args] (e/get-app-fn-args y)]
                 (when-let [[cls inst] (and (e/const? h) (= 2 (count args)) (spellings (e/const-name h)))]
                   (e/app* (const cls [lvl/zero]) (const "Int") (const inst)
                           (omega-spelling (first args)) (omega-spelling (second args))))))))

(defn- by-fact
  "`r = true` from the branch's fact `h : d = v` and a proof of `r[d := v] = true`: Lean's
  `h ▸ p`, `@Eq.rec Bool v (fun b _ => r[d := b] = true) p d (Eq.symm h)`.  A decision the
  branch has already split is decided by its fact, not split again."
  [st r [h d v]]
  (let [b (new-id)
        t (new-id)
        body (eq-bool (replace-term r d (e/fvar b)) btrue)
        motive (abstract-lam (nm "b") bool-ty
                             (abstract-lam (nm "t") (eq-bool v (e/fvar b)) body t)
                             b)
        p (prove st (replace-term r d v))]
    (e/app* (const "Eq.rec" [lvl/zero one]) bool-ty v motive p d
            (e/app* (const "Eq.symm" [one]) bool-ty d v (e/fvar h)))))

(defn- fact-proof
  "The proof of p (or ¬p) from the local h : decide p inst = v."
  [[h d v]]
  (let [[_ [p inst]] (e/get-app-fn-args d)]
    (if (= v btrue)
      [(omega-spelling p) (e/app* (const "of_decide_eq_true") p inst (e/fvar h))]
      [(e/app (const "Not") (omega-spelling p)) (e/app* (const "of_decide_eq_false") p inst (e/fvar h))])))

(defn- refute
  "A proof of `False` from the branch's facts, by omega over the Int parameters they read."
  [{:keys [facts params omega-cache]}]
  (let [fs (mapv fact-proof facts)
        mentioned (reduce into #{} (map (comp fvar-ids first) fs))
        ints (filterv (fn [[id _ _]] (contains? mentioned id)) params)
        body (reduce (fn [acc [p _]] (e/arrow p acc)) (const "False") (rseq fs))
        goal (reduce (fn [acc [id n ty]] (e/forall' n ty (e/abstract1 acc id) :default)) body (rseq ints))
        pf (or (get @omega-cache goal)
               (let [[_ pf] (a/prove-law (mapv (comp str second) ints) goal '[(intros) (omega)])]
                 (swap! omega-cache assoc goal pf)
                 pf))]
    (reduce e/app pf (concat (map (comp e/fvar first) ints) (map second fs)))))

(defn- prove
  "A proof of `lhs = true` in the branch `st`."
  [st lhs]
  (when (> (swap! (:nodes st) inc) max-nodes)
    (throw (ex-info "clj-model: the split takes too many cases" {::reason :too-many})))
  (let [bools (:bools st)
        bool-in (fn [x] (some #(when (contains? bools %) (e/fvar %)) (fvar-ids x)))]
    (loop [r (whnf st lhs)]
      (config/check-deadline!)
      (cond
        (= r btrue) (refl-bool btrue)
        (= r bfalse) (e/app* (const "False.elim" [lvl/zero]) (eq-bool lhs btrue) (refute st))
        :else
        (let [[r blk] (expose st r)]
          (cond
            (not (or (e/fvar? blk) (decide-app? blk)))
            (throw (ex-info (str "clj-model: the statement is stuck on " (let [t (e/->string blk)] (subs t 0 (min 300 (count t)))))
                            {::reason :stuck}))
            (e/fvar? blk) (if (contains? bools (e/fvar-id blk))
                            (split-bool st r blk)
                            (throw (ex-info "clj-model: the statement is stuck on a parameter" {::reason :stuck})))
            :else
            ;; a decision the parameters in it do not decide (a count of a list whose
            ;; elements hold them) is reduced where it is; else a Bool parameter it reads
            ;; is split, and failing that the decision itself
            (let [v (whnf-full st blk)]
              (cond (#{btrue bfalse} v) (recur (whnf st (replace-term r blk v)))
                    (bool-in blk) (split-bool st r (bool-in blk))
                    (seq (fvar-ids blk))
                    (let [d (decision-normal st blk)
                          r (if (= d blk) r (replace-term r blk d))]
                      (if-let [fact (some #(when (= d (second %)) %) (:facts st))]
                        (by-fact st r fact)
                        (split-decision st r d)))
                    :else (throw (ex-info "clj-model: a closed decision does not reduce" {::reason :stuck}))))))))))

(defn proof
  "A proof of `goal`, `∀ ps, lhs = true` over Bool and Int binders, by reduction and splits
  (see the namespace doc), or a throw."
  [env goal]
  (loop [T goal params []]
    (if (e/forall? T)
      (let [id (new-id)]
        (recur (e/instantiate1 (e/forall-body T) (e/fvar id))
               (conj params [id (e/forall-name T) (e/forall-type T)])))
      (let [[_ args] (e/get-app-fn-args T)
            st {:env env
                :lctx (reduce (fn [l [id n ty]] (red/lctx-add-local l id n ty)) (red/empty-lctx) params)
                :bools (set (keep (fn [[id _ ty]] (when (= ty bool-ty) id)) params))
                :params params
                :facts []
                :nodes (atom 0)
                ;; the locals have no values, and a branch's hypotheses only add locals
                :cache (java.util.HashMap.)
                :full-cache (java.util.HashMap.)
                :omega-cache (atom {})}
            body (prove st (nth args 1))]
        (reduce (fn [acc [id n ty]] (abstract-lam n ty acc id)) body (rseq params))))))
