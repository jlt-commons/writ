(ns writ.lean.clj-model.split
  "A conformance proof by reduction, split where it is stuck.

  A law's conformance statement `∀ p…, Option.isSome (Option.bind (law.clj (enc p)…) decBool)
  = true` (writ.lean.clj-model.boundary) is reduced with its parameters free: whnf, a
  decision about a parameter (`Decidable.decide p inst`, p reading one) left folded.  A
  branch that reduces to `true` is closed by `Eq.refl` (the kernel reduces the left side to
  check it, as `decide` leaves a closed Bool equation to the kernel).  Else the term is
  stuck, and the major premise that blocks it is found (`expose`):
  - a Bool parameter `c`: `Bool.casesOn (motive := fun c => r[c] = true) c P_false P_true`,
    each branch the same search with `c` a constructor (check-finite-conforms!'s proof,
    taken one blocking parameter at a time, so only the cases the model reads are split);
  - a decision: reduced in place when the parameters in it do not decide it (a count of a
    list whose elements hold them); else a Bool parameter it reads is split; else, over the
    Int parameters, its Int operands are reduced to numerals where they have one and its
    Bool cased, `Bool.casesOn (motive := fun b => decide p inst = b → r[b] = true)
    (decide p inst) (fun h => P_false) (fun h => P_true) rfl` (Lean's `generalize h :
    decide p = b` then `cases b`), each branch keeping `h`;
  - anything else (a match on a parameter of another type): the innermost Bool on the way
    to it, a `Bool.rec`'s major or a Bool projection of a stuck structure, cased the same.
  A Bool cased above and met again in a branch is rewritten by its `h` (`h ▸`), not cased
  again.  A branch that reduces to `false` is closed by `False.elim` of omega's proof that
  the branch's decisions that are Int comparisons (`of_decide_eq_true h : p`,
  `of_decide_eq_false h : ¬p`) contradict each other: only that linear arithmetic is left
  to a tactic.  Only the branches a reduction reaches are split, so a law whose hypothesis
  fails on a case costs one reduction (the default script's `simp` normalises every branch
  of every `if`, the dead ones included, and over quint's lock's eight Bool choices ran out
  of memory).

  Reduction is writ.lean.reduce's whnf (Lean's Meta whnf) with a cache for the search
  (Lean's whnfCache).  The proof term is checked by the kernel against the statement
  boundary/define-modelled! made, like any other: this namespace is untrusted.  It throws
  where omega cannot refute a false branch, where the reduction is stuck on no Bool, or past
  its step budget; the caller then runs the default script."
  (:require [writ.kernel.expr :as k]
            [writ.kernel.tc :as ktc]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.state :as state]
            [writ.lean.clj-model.boundary :as b]))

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

(defn- fail! [msg] (throw (ex-info (str "clj-model split: " msg) {::failed true})))

(def max-steps
  "The most branches one proof takes: a split, a rewrite of a decision taken above, or a
   leaf each cost one (quint's ballot takes about 1500)."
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

(defn- bool-typed? [{:keys [tc]} x]
  (try (= bool-ty (ktc/whnf tc (ktc/infer-type tc x))) (catch Throwable _ false)))

(defn- expose
  "[x' b s]: the stuck whnf `x` with the major premise that keeps it from reducing put in
  whnf, down to the term `b` that blocks it, x' defeq x and holding b; and s the innermost
  Bool on that chain (a `Bool.rec`'s major, or a Bool projection of a stuck structure),
  which the search splits when b is no Bool parameter or decision.  The whnf reduces a
  stuck recursor's major only to test it, so the blocking term is not in x until it is put
  back."
  [{:keys [env] :as st} x]
  (let [[h args] (e/get-app-fn-args x)]
    (cond
      (or (e/fvar? x) (decide-app? x)) [x x nil]
      (e/proj? x) (let [[s' b bs] (expose st (whnf st (e/proj-struct x)))
                        x' (e/proj (e/proj-type-name x) (e/proj-idx x) s')]
                    [x' b (or bs (when (bool-typed? st x') x'))])
      (e/proj? h) (let [[h' b bs] (expose st h)]
                    [(apply e/app* h' args) b bs])
      (e/const? h)
      (let [ci (env/lookup env (e/const-name h))
            i (when (and ci (env/recursor? ci))
                (+ (:num-params ci) (:num-motives ci) (:num-minors ci) (:num-indices ci)))]
        (if (and i (< i (count args)))
          (let [[m' b bs] (expose st (whnf st (nth args i)))]
            [(apply e/app* h (assoc (vec args) i m')) b
             (or bs (when (= (nm "Bool.rec") (e/const-name h)) m'))])
          [x x nil]))
      :else [x x nil])))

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

(defn- int-operands
  "The two Int operands of comparison p (`Int.le a b`, `Int.lt a b`, `@LE.le Int _ a b`,
  `@LT.lt Int _ a b`, `@Eq Int a b`, under a `Not`), or nil when p is no Int comparison."
  [p]
  (let [[h args] (e/get-app-fn-args p)
        hn (when (e/const? h) (name/->string (e/const-name h)))
        int (const "Int")]
    (case hn
      ("Int.le" "Int.lt") (when (= 2 (count args)) args)
      ("LE.le" "LT.lt") (when (and (= 4 (count args)) (= int (first args))) (drop 2 args))
      "Eq" (when (and (= 3 (count args)) (= int (first args))) (rest args))
      "Not" (when (= 1 (count args)) (int-operands (first args)))
      nil)))

(defn- decision-normal
  "The decision d with the operands of an Int comparison in `int-normal` form: defeq d."
  [st d]
  (if-let [ops (when (decide-app? d) (int-operands (first (e/get-app-args d))))]
    (reduce (fn [d a] (let [a' (int-normal st a)] (if (= a a') d (replace-term d a a'))))
            d ops)
    d))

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
  "A proof of `False` from the branch's facts that are Int comparisons, by omega over the
  Int parameters they read; throws when omega finds none."
  [{:keys [facts params omega-cache]}]
  (let [fs (mapv fact-proof (filter (fn [[_ d]] (and (decide-app? d) (int-operands (first (e/get-app-args d)))))
                                    facts))
        mentioned (reduce into #{} (map (comp fvar-ids first) fs))
        ints (filterv (fn [[id _ _]] (contains? mentioned id)) params)
        body (reduce (fn [acc [p _]] (e/arrow p acc)) (const "False") (rseq fs))
        goal (reduce (fn [acc [id n ty]] (e/forall' n ty (e/abstract1 acc id) :default)) body (rseq ints))
        pf (or (get @omega-cache goal)
               (let [[_ pf] (try (a/prove-law (mapv (comp str second) ints) goal '[(intros) (omega)])
                                 (catch clojure.lang.ExceptionInfo t
                                   (when (= :writ.lean/budget (:kind (ex-data t))) (throw t))
                                   (fail! "a branch reduces to false, and omega does not refute its decisions")))]
                 (swap! omega-cache assoc goal pf)
                 pf))]
    (reduce e/app pf (concat (map (comp e/fvar first) ints) (map second fs)))))

(defn- split-at
  "Split the open Bool `d` blocking `r`: decided by the branch's fact when it has one."
  [st r d]
  (if-let [fact (some #(when (= d (second %)) %) (:facts st))]
    (by-fact st r fact)
    (split-decision st r d)))

(defn- bool-in
  "A Bool parameter of the branch that occurs in x, as its local, or nil."
  [{:keys [bools]} x]
  (some #(when (contains? bools %) (e/fvar %)) (fvar-ids x)))

(defn- at-decision
  "The stuck `r` blocked by the decision `d`: [:reduced r'] when the parameters in it do not
  decide it (a count of a list whose elements hold them), r' with it reduced in place; else
  [:proof p], a Bool parameter it reads split, failing that the decision itself."
  [st r d]
  (let [v (whnf-full st d)]
    (cond (#{btrue bfalse} v) [:reduced (replace-term r d v)]
          (bool-in st d) [:proof (split-bool st r (bool-in st d))]
          (seq (fvar-ids d)) (let [d' (decision-normal st d)]
                               [:proof (split-at st (if (= d d') r (replace-term r d d')) d')])
          :else (fail! "a closed decision does not reduce"))))

(defn- prove
  "A proof of `lhs = true` in the branch `st`."
  [st lhs]
  (when (neg? (swap! (:steps st) dec)) (fail! "past the step budget"))
  (loop [r (whnf st lhs)]
    (config/check-deadline!)
    (cond
      (= r btrue) (refl-bool btrue)
      (= r bfalse) (e/app* (const "False.elim" [lvl/zero]) (eq-bool lhs btrue) (refute st))
      :else
      (let [[r blk bs] (expose st r)]
        (cond
          (and (e/fvar? blk) (contains? (:bools st) (e/fvar-id blk))) (split-bool st r blk)
          (decide-app? blk) (let [[k x] (at-decision st r blk)]
                              (if (= :reduced k) (recur (whnf st x)) x))
          ;; stuck on something else (a match on a parameter of another type): the
          ;; innermost Bool on the way to it
          (and bs (bool-in st bs)) (split-bool st r (bool-in st bs))
          (and bs (seq (fvar-ids bs))) (split-at st r bs)
          :else (fail! "stuck on no Bool"))))))

(defn proof
  "A proof term of `goal` (`∀ p…, lhs = true`, closed) by reduction and splits (see the
  namespace doc), or a throw.  opts: :steps, the most branches (default `max-steps`);
  :deadline, a System/nanoTime past which it gives up (default config/*deadline*)."
  [env goal & [{:keys [steps deadline] :or {steps max-steps}}]]
  (binding [config/*deadline* (or deadline config/*deadline*)]
    (let [tc (ktc/mk-tc env)]
      (loop [T goal params []]
        (if (e/forall? T)
          (let [id (new-id)]
            (ktc/add-local! tc id (e/forall-name T) (e/forall-type T))
            (recur (e/instantiate1 (e/forall-body T) (e/fvar id))
                   (conj params [id (e/forall-name T) (e/forall-type T)])))
          (let [[h args] (e/get-app-fn-args T)
                _ (when-not (and (= (const "Eq" [one]) h) (= 3 (count args)) (= btrue (nth args 2)))
                    (fail! "not a statement `… = true`"))
                st {:env env
                    :tc tc
                    :lctx (reduce (fn [l [id n ty]] (red/lctx-add-local l id n ty)) (red/empty-lctx) params)
                    :bools (set (keep (fn [[id _ ty]] (when (= ty bool-ty) id)) params))
                    :params params
                    :facts []
                    :steps (atom steps)
                    ;; the locals have no values, and a branch's hypotheses only add locals
                    :cache (java.util.HashMap.)
                    :full-cache (java.util.HashMap.)
                    :omega-cache (atom {})}
                body (prove st (nth args 1))]
            (reduce (fn [acc [id n ty]] (abstract-lam n ty acc id)) body (rseq params))))))))

(defn check-split-conforms!
  "Admit `f.conforms` with a `proof` the kernel checks; mark f :proved. Throws when no proof is
   found or the kernel rejects it."
  [f]
  (let [{:keys [pairs statement] :as i} (b/info f)
        goal (:type-ansatz (a/elab-signature (a/env) pairs statement))
        p (proof (a/env) goal {:deadline config/*deadline*})]
    (swap! state/lean-env env/check-constant (env/mk-thm (name/from-string (str f ".conforms")) [] goal p))
    (reset! (:status i) :proved)
    :proved))
