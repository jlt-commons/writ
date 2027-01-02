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
  - a match on a local of an Option, Prod or List type (a record's value codec matches its
    Opt fields, a collection its elements): `I.casesOn` on it, each branch the search with
    it a constructor of fresh locals; a Prod parameter is taken in its parts from the start,
    so a value codec's other entries are a local of their own; a list's tail is not cased
    (that is induction, left to the script);
  - anything else (a match on a parameter of another type): the innermost Bool on the way
    to it, a `Bool.rec`'s major or a Bool projection of a stuck structure, cased the same.
  - an op on an open record's other entries (writ.lean.clj-model.open): a lookup, assoc or
    dissoc of a key the record names rewritten by the lemmas that it is absent there; of a
    keyword it does not name, by the keyword's total op (`findKw`, `assocKw`, `dissocKw`),
    which a later lookup steps through; a lookup the other entries decide cased,
    `Option.casesOn` keeping its equation, the found value proved plain when the other
    entries are (`CljM.plain_findKw`) and open to one top-level `CljM.V` constructor case
    with its lookup equation preserved (its fields not cased again); anything else refused
    at once (`:open-record`).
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
  (:require [clojure.string :as str]
            [writ.kernel.expr :as k]
            [writ.kernel.tc :as ktc]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.reduce :as red]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.proof :as proof]))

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

(defn- fail-rest!
  "The proof is stuck on an open record's other entries, which no lemma speaks of: the law
  depends on them (it compares, counts or walks the whole record). ::open-rest tells the
  caller not to run the default script, which would be stuck there too, after its budget."
  [msg]
  (throw (ex-info (str "clj-model split: stuck on a record's other entries, " msg) {::failed true ::open-rest true})))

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

(declare whnf)

(defn- head-name
  "The name of x's head constant, or nil."
  [x]
  (let [h (e/get-app-fn x)] (when (e/const? h) (name/->string (e/const-name h)))))

(defn- ctor-app?
  "Is x (a whnf) a constructor of `CljM.V`?"
  [x]
  (boolean (some-> (head-name x) (str/starts-with? "CljM.V.v"))))

(defn- rest-chain?
  "Is the whnf x an open record's other entries (writ.lean.clj-model.open): a `dropK`, or an
  `appendE` whose chain is one, left folded on a chain it cannot walk?"
  [x]
  (contains? #{"CljM.dropK" "CljM.appendE" "CljM.assocKw" "CljM.dissocKw"} (head-name x)))

(def ^:private chain-ops
  "The chain ops writ.lean.clj-model.open's lemmas speak of, by the index of their chain."
  {"CljM.find" [2 1] "CljM.findEC" [2 1] "CljM.assocC" [3 2] "CljM.dissocC" [2 1]})

(declare on-rest? reads-rest?)

(defn- reaches-rest?
  "Does an op on key k, as written, walk chain c down to an open record's other entries
  (a `dropK`, `dropAll` or `restOf` of one)? Not when c names k first (a `ventry`, the first
  chain of an `appendE`: the op finds it by reduction alone), nor when c ends at no other
  entries: a parameter in an entry's value (a record held in a record) is no part of the
  chain the op walks."
  [st k c]
  (loop [cs [c] whnfd #{}]
    (when-let [[c & more] (seq cs)]
      (case (head-name c)
        "CljM.V.ventry" (let [[k2 _ t] (e/get-app-args c)] (when-not (= k k2) (recur (cons t more) whnfd)))
        "CljM.appendE" (recur (concat (e/get-app-args c) more) whnfd)
        ("CljM.dropK" "CljM.dropAll" "CljM.restOf" "CljM.assocKw" "CljM.dissocKw") (on-rest? st c)
        (cond (and (e/fvar? c) ((:rest st) (e/fvar-id c))) true
              (or (whnfd c) (not (e/has-fvar-flag c))) (recur more whnfd)
              :else (let [w (whnf st c)] (recur (cons w more) (conj whnfd c w))))))))

(defn- plain-rest-or-opaque?
  "Does `x` touch an open record's other entries or an opaque value read from them?"
  [st x]
  (or (on-rest? st x) (boolean (some (:opaque st) (fvar-ids x)))))

(defn- rest-folded?
  "Is x an application the search keeps folded at an open record's other entries: a `restOf`
  of them, a `dropK` of a chain whose whnf is no constructor, an `appendE`, `keysC`, `valsC` or `entriesC` of
  such a chain, or a lookup, assoc or
  dissoc on a chain that holds them, which writ.lean.clj-model.open's lemmas step through
  (`rest-step`), or such an op of a keyword the record does not name (`assocKw`, `dissocKw`,
  `findKw`)? The op's own reduction would walk the chain by projections of its structural
  recursion, and stop at the other entries with no call of the op left to rewrite."
  [st x]
  (when (and (seq (:rest st)) (e/has-fvar-flag x))
    (let [n (head-name x)
          args (e/get-app-args x)]
      (case n
        "CljM.dropK" (and (= 2 (count args)) (not (ctor-app? (whnf st (second args)))))
        ;; the other entries themselves: its whnf is a match on them, which no op can walk
        "CljM.restOf" (= 1 (count args))
        "CljM.assocKw" (and (= 3 (count args)) (not (ctor-app? (whnf st (nth args 2)))))
        "CljM.dissocKw" (and (= 2 (count args)) (not (ctor-app? (whnf st (second args)))))
        "CljM.findKw" (and (= 2 (count args)) (reaches-rest? st (e/app (const "CljM.V.vkw") (first args)) (second args)))
        "CljM.appendE" (and (= 2 (count args)) (rest-chain? (whnf st (first args))))
        ("CljM.keysC" "CljM.valsC" "CljM.entriesC") (and (= 1 (count args)) (rest-chain? (whnf st (first args))))
        ;; whether values that hold them are plain (CljM.sameId_self)
        "CljM.plain" (and (= 1 (count args)) (plain-rest-or-opaque? st x))
        (when-let [[arity i] (chain-ops n)]
          (and (= arity (count args)) (reaches-rest? st (first args) (nth args i))))))))

(defn- same-folded?
  "Is x `CljM.sameId a b` (writ.spec/same's same-term test) of terms that hold a parameter?
  The search takes it whole (`same-step`): its reduction would split on every scalar in a
  and b, where one term on both sides is true at once (CljM.sameId_self), and any other
  pair is one split, its false branch the model's same (CljM.sameV) as before."
  [x]
  (and (e/has-fvar-flag x) (= "CljM.sameId" (head-name x)) (= 2 (count (e/get-app-args x)))))

(defn- whnf
  "x's whnf, decisions about the parameters left folded, writ.spec/same's same-term test
  (`same-folded?`), and the ops on an open record's other entries (`rest-folded?`)."
  [{:keys [env lctx cache] :as st} x]
  (red/whnf env x lctx {:keep-folded? #(or (open-decision? %) (same-folded? %) (rest-folded? st %)) :cache cache}))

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

(def ^:private seq-of-entries
  "The ops that take a chain of entries to the chain of their keys, values or entries, one
  element for each."
  #{"CljM.keysC" "CljM.valsC" "CljM.entriesC"})

(defn- clen-normal
  "Nat term n, a `CljM.clen` of a chain that ends in an open record's other entries, as
  `1 + (1 + … clen rest)` (CljM.clen_ventry, CljM.clen_vcons, by rfl), so omega reads a count
  of a record's named entries and its others; of their keys, values or entries the same,
  `1 + … clen (keysC rest)` (`count-facts` relates the last two); defeq n. Any other n
  unchanged."
  [st n]
  (let [[h [c :as args]] (e/get-app-fn-args n)
        clen (const "CljM.clen")
        ;; `1 + clen t`, as CljM.clen_vcons states it
        succ (fn [t] (let [[_ [_ _ rhs]] (e/get-app-fn-args (ktc/infer-type (:tc st) (e/app* (const "CljM.clen_vcons") t t)))
                           [rh rargs] (e/get-app-fn-args rhs)]
                       (apply e/app* rh (conj (pop (vec rargs)) (clen-normal st (e/app clen t))))))
        [f [x :as fargs]] (when c (e/get-app-fn-args c))]
    (cond
      (not (and (= "CljM.clen" (head-name h)) (= 1 (count args)))) n
      ;; keys, vals or seq of a chain: one element for each of its entries, walked here as
      ;; the op's own reduction would (its recursive call is a projection, not a call)
      (and f (seq-of-entries (head-name f)) (= 1 (count fargs)))
      (let [x' (whnf st x)]
        (case (head-name x')
          "CljM.V.vnil" (e/lit-nat 0)
          "CljM.V.ventry" (succ (e/app f (nth (e/get-app-args x') 2)))
          (if (rest-chain? x') (e/app clen (e/app f x')) n)))
      :else
      (let [c' (whnf st c)
            [_ cargs] (e/get-app-fn-args c')]
        (case (head-name c')
          "CljM.V.vnil" (e/lit-nat 0)
          "CljM.V.ventry" (succ (nth cargs 2))
          "CljM.V.vcons" (succ (nth cargs 1))
          ;; the other entries: one atom for omega however the model reached them
          (if (rest-chain? c') (e/app clen c') n))))))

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
              (if-let [n (numeral st (first wargs))]
                (e/app wh (e/lit-nat n))
                (let [n' (clen-normal st (first wargs))] (if (= n' (first wargs)) x (e/app wh n'))))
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
                       ;; the tc knows it too: a proof from the fact (`plain-proof`) is typed
                       _ (ktc/add-local! (:tc st) h (nm "h") ty)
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

(def ^:private count-lemmas
  {"CljM.keysC" "CljM.clen_keysC_dropK" "CljM.valsC" "CljM.clen_valsC_dropK" "CljM.entriesC" "CljM.clen_entriesC_dropK"})

(defn- count-facts
  "[prop proof] of `clen (keysC (dropK k c)) = clen (dropK k c)` (writ.lean.clj-model.open),
  and of valsC and entriesC, for each such count in the props `ps`: the keys of a record's
  other entries number its entries."
  [st ps]
  (let [found (volatile! #{})]
    (doseq [p ps]
      (k/replace p (fn [y _] (not (e/has-fvar-flag y)))
                 (fn [y _]
                   (let [[h [x :as args]] (e/get-app-fn-args y)]
                     (when (and (= "CljM.clen" (head-name h)) (= 1 (count args)))
                       (let [[f [d :as fargs]] (e/get-app-fn-args x)]
                         (when (and (count-lemmas (head-name f)) (= 1 (count fargs))
                                    (= "CljM.dropK" (head-name d)) (= 2 (count (e/get-app-args d))))
                           (vswap! found conj [(head-name f) d])))))
                   nil)))
    (mapv (fn [[f d]]
            (let [pf (apply e/app* (const (count-lemmas f)) (e/get-app-args d))]
              [(ktc/infer-type (:tc st) pf) pf]))
          @found)))

(defn- string-equations
  "The branch's facts that compare a String (a String, keyword or symbol parameter's name)
  with a literal: [x lit v fact], v whether they are equal."
  [facts]
  (keep (fn [[_ d v :as f]]
          (when (decide-app? d)
            (let [p (first (e/get-app-args d))
                  [_ args] (e/get-app-fn-args p)]
              (when (and (= "Eq" (head-name p)) (= 3 (count args)) (= (const "String") (first args)))
                (let [[_ a b] args]
                  (cond (and (e/lit-str? b) (not (e/lit-str? a))) [a b v f]
                        (and (e/lit-str? a) (not (e/lit-str? b))) [b a v f]))))))
        facts))

(defn- string-refutation
  "A proof of `False` from two of the branch's facts that say a String is two different
  literals, or is and is not one; or nil. `x = l1` and `x = l2` give `l1 = l2`, which
  `decide` refutes; the facts' own decisions read `l = x` the other way round."
  [st]
  (let [eqs (string-equations (:facts st))
        str-ty (const "String")
        ;; x = l from the fact h : decide (x = l) = true (or l = x)
        eq-of (fn [x l [h d]]
                (let [[_ [p inst]] (e/get-app-fn-args d)
                      pf (e/app* (const "of_decide_eq_true") p inst (e/fvar h))
                      [_ [_ a]] (e/get-app-fn-args p)]
                  (if (= a x) pf (e/app* (const "Eq.symm" [one]) str-ty l x pf))))
        ne-of (fn [[h d]]
                (let [[_ [p inst]] (e/get-app-fn-args d)]
                  [p (e/app* (const "of_decide_eq_false") p inst (e/fvar h))]))]
    (first
     (for [[x l1 v1 f1] eqs [y l2 v2 f2] eqs
           :when (and (= x y) (= btrue v1))
           :let [same? (= (e/lit-str-val l1) (e/lit-str-val l2))]
           :when (or (and (= btrue v2) (not same?)) (and (= bfalse v2) same?))]
       (let [p1 (eq-of x l1 f1)]
         (if same?
           ;; ¬(x = l) (or ¬(l = x)) of x = l
           (let [[p n] (ne-of f2)
                 [_ [_ a]] (e/get-app-fn-args p)]
             (e/app n (if (= a x) p1 (e/app* (const "Eq.symm" [one]) str-ty x l1 p1))))
           (let [p2 (eq-of x l2 f2)
                 l12 (e/app* (const "Eq" [one]) str-ty l1 l2)
                 inst (e/app* (const "instDecidableEqString") l1 l2)
                 ne (e/app* (const "of_decide_eq_false") l12 inst (refl-bool bfalse))]
             (e/app ne (e/app* (const "Eq.trans" [one]) str-ty l1 x l2
                               (e/app* (const "Eq.symm" [one]) str-ty x l1 p1) p2)))))))))

(defn- refl-refutation
  "A proof of `False` from a branch fact `h : decide (a = a) = false` (`¬(a = a)`), or nil."
  [st]
  (first
   (for [[h d v] (:facts st)
         :when (and (= bfalse v) (decide-app? d))
         :let [[_ [p inst]] (e/get-app-fn-args d)
               [eq-h args] (e/get-app-fn-args p)]
         :when (and (= "Eq" (head-name p)) (= 3 (count args)) (= (nth args 1) (nth args 2)))]
     (e/app (e/app* (const "of_decide_eq_false") p inst (e/fvar h))
            (e/app* (const "Eq.refl" (e/const-levels eq-h)) (first args) (nth args 1))))))

(declare refute-ints)

(defn- refute
  "A proof of `False` from the branch's facts: a reflexive equality negated
  (`refl-refutation`), a String said to be two literals (`string-refutation`), or Int
  comparisons, by omega over the Int parameters they read, and the counts of a record's keys
  those read (`count-facts`); throws when none finds one."
  [st]
  (or (refl-refutation st) (string-refutation st) (refute-ints st)))

(defn- refute-ints
  "A proof of `False` from the branch's facts that are Int comparisons, by omega over the
  Int parameters they read, and the counts of a record's keys those read (`count-facts`);
  throws when omega finds none."
  [{:keys [facts params omega-cache] :as st}]
  (let [fs (mapv fact-proof (filter (fn [[_ d]] (and (decide-app? d) (int-operands (first (e/get-app-args d)))))
                                    facts))
        fs (into (count-facts st (map first fs)) fs)
        mentioned (reduce into #{} (map (comp fvar-ids first) fs))
        ints (filterv (fn [[id _ _]] (contains? mentioned id)) params)
        body (reduce (fn [acc [p _]] (e/arrow p acc)) (const "False") (rseq fs))
        goal (reduce (fn [acc [id n ty]] (e/forall' n ty (e/abstract1 acc id) :default)) body (rseq ints))
        pf (or (get @omega-cache goal)
               (let [[_ pf] (try (a/prove-law (mapv (comp str second) ints) goal '[(intros) (omega)])
                                 (catch clojure.lang.ExceptionInfo t
                                   (when (config/budget-error? t) (throw t))
                                   (if (or (:from-opaque st)
                                           (seq (:lookups st))
                                           (some #(or (reads-rest? st (second %)) (some (:opaque st) (fvar-ids (second %)))) facts))
                                     (fail-rest! "a branch reduces to false on a decision about them")
                                     (fail! "a branch reduces to false, and omega does not refute its decisions"))))]
                 (swap! omega-cache assoc goal pf)
                 pf))]
    (reduce e/app pf (concat (map (comp e/fvar first) ints) (map second fs)))))

(defn- rest-ids
  "The ids of `params` of type `CljM.V`: an open record's other entries
  (writ.lean.clj-model.laws, `CljM.encV`)."
  [params]
  (set (keep (fn [[id _ ty]] (when (= (const "CljM.V") ty) id)) params)))

(defn- on-rest?
  "Does x read an open record's other entries?"
  [{:keys [rest]} x]
  (boolean (and (seq rest) (e/has-fvar-flag x) (some rest (fvar-ids x)))))

(defn- reads-rest?
  "Does x read an open record's other entries themselves (a `restOf`, or an op left folded
  on them), not only a parameter of a record held in one of its named entries?"
  [st x]
  (let [hit (volatile! false)]
    (when (on-rest? st x)
      (k/replace x (fn [y _] (or @hit (not (e/has-fvar-flag y))))
                 (fn [y _] (when (and (or (= "CljM.restOf" (head-name y)) (rest-folded? st y))
                                      (on-rest? st y))
                             (vreset! hit true) y))))
    @hit))

(defn- lemma [s & args] (apply e/app* (const s) args))

(defn- some-none?
  "Is x (a whnf) `some none`?"
  [x]
  (let [[h [_ o]] (e/get-app-fn-args x)]
    (and (= "Option.some" (head-name h)) o (= "Option.none" (head-name o)))))

(defn- absent
  "A proof of `find k c = some none` (key k is not in chain c), or nil: c a `dropK` of k
  (CljM.find_dropK_self) or of another key over a chain k is absent from
  (CljM.find_dropK), an `appendE` of two such chains (CljM.find_appendE), or a chain the
  reduction finds k absent from (`Eq.refl`)."
  [st k c]
  (let [c (whnf st c)
        [_ args] (e/get-app-fn-args c)]
    (case (head-name c)
      "CljM.dropK" (let [[j y] args]
                     (if (= j k)
                       (lemma "CljM.find_dropK_self" k y)
                       (some->> (absent st k y) (lemma "CljM.find_dropK" k j y))))
      "CljM.appendE" (let [[d x] args]
                       (when-let [pd (absent st k d)]
                         (when-let [px (absent st k x)]
                           (let [ty (ktc/infer-type (:tc st) px)
                                 [_ [t _ rhs]] (e/get-app-fn-args ty)
                                 step (lemma "CljM.find_appendE" k d x pd)]
                             (e/app* (const "Eq.trans" [one]) t (e/app* (const "CljM.find") k c)
                                     (e/app* (const "CljM.find") k x) rhs step px)))))
      (let [f (e/app* (const "CljM.find") k c)]
        (when (some-none? (whnf st f))
          (let [ty (ktc/infer-type (:tc st) f)]
            (e/app* (const "Eq.refl" [one]) ty f)))))))

(defn- kw-of
  "The String s of a closed key k whose whnf is the keyword `vkw s`, or nil."
  [st k]
  (when-not (e/has-fvar-flag k)
    (let [w (whnf-full st k)]
      (when (= "CljM.V.vkw" (head-name w)) (first (e/get-app-args w))))))

(defn- chain-proof
  "A proof of `chainQ c = true` (c is a chain of entries, writ.lean.clj-model.open), or nil:
  c an open record's other entries (a `dropK` of any key, an `appendE`, `assocKw` or
  `dissocKw` of chains) after its named entries."
  [st c]
  (let [c (whnf st c)
        [_ args] (e/get-app-fn-args c)]
    (case (head-name c)
      "CljM.V.vnil" (refl-bool btrue)
      "CljM.V.ventry" (let [[k w r] args] (some->> (chain-proof st r) (lemma "CljM.chainQ_ventry" k w r)))
      "CljM.restOf" (apply lemma "CljM.chainQ_restOf" args)
      "CljM.dropK" (apply lemma "CljM.chainQ_dropK" args)
      "CljM.appendE" (let [[a b] args
                           pa (chain-proof st a)
                           pb (when pa (chain-proof st b))]
                       (when pb (lemma "CljM.chainQ_appendE" a b pa pb)))
      "CljM.assocKw" (let [[k v y] args] (some->> (chain-proof st y) (lemma "CljM.chainQ_assocKw" k v y)))
      "CljM.dissocKw" (let [[k y] args] (some->> (chain-proof st y) (lemma "CljM.chainQ_dissocKw" k y)))
      nil)))

(defn- kw-equation
  "A proof of `blk = some …`, blk a lookup, assoc or dissoc of a keyword on chain c that may
  hold it among an open record's other entries: the op answers, with the total op of the
  keyword (writ.lean.clj-model.open, CljM.find_kw), or nil."
  [st n args c]
  (when-let [s (kw-of st (first args))]
    (when-let [h (chain-proof st c)]
      (case n
        "CljM.find" (lemma "CljM.find_kw" s c h)
        "CljM.findEC" (lemma "CljM.findEC_kw" s c h)
        "CljM.assocC" (lemma "CljM.assocC_kw" s (args 1) c h)
        "CljM.dissocC" (lemma "CljM.dissocC_kw" s c h)))))

(defn- kw-differs?
  "Is `kwIs s (vkw s2)` false by reduction (s and s2 two different keywords' names)?"
  [st s s2]
  (= bfalse (whnf-full st (e/app* (const "CljM.kwIs") s (e/app (const "CljM.V.vkw") s2)))))

(defn- eq-trans
  "Transitivity of equality (`Eq.trans eq1 eq2`) in `Type 0`."
  [st eq1 eq2]
  (let [[_ [t lhs mid]] (e/get-app-fn-args (ktc/whnf (:tc st) (ktc/infer-type (:tc st) eq1)))
        [_ [_ _ rhs]] (e/get-app-fn-args (ktc/whnf (:tc st) (ktc/infer-type (:tc st) eq2)))]
    (e/app* (const "Eq.trans" [one]) t lhs mid rhs eq1 eq2)))

(def ^:private opt-v-ty (e/app (const "Option" [lvl/zero]) (const "CljM.V")))
(def ^:private none-v (e/app (const "Option.none" [lvl/zero]) (const "CljM.V")))
(def ^:private opt-bool-ty (e/app (const "Option" [lvl/zero]) bool-ty))
(def ^:private some-false (e/app* (const "Option.some" [lvl/zero]) bool-ty bfalse))

(defn- keq-kw-false?
  "Is `keq j (vkw s)` definitionally `some false` (closed key j distinct from keyword s)?"
  [st j s]
  (and (not (e/has-fvar-flag j))
       (= some-false (whnf-full st (e/app* (const "CljM.keq") j (e/app (const "CljM.V.vkw") s))))))

(defn- non-kw-ctor?
  "Is k (a whnf) a `CljM.V` constructor other than `CljM.V.vkw`?"
  [st k]
  (let [w (whnf st k)
        n (head-name w)]
    (boolean (and n (str/starts-with? n "CljM.V.v") (not= "CljM.V.vkw" n)))))

(declare distinct-proof)

(defn- findKw-none-proof
  "A proof of `findKw s c = none` (keyword s is absent from chain c), or nil."
  [st s c]
  (let [c (whnf st c)
        [_ args] (e/get-app-fn-args c)
        false-refl (refl-bool bfalse)]
    (case (head-name c)
      "CljM.V.vnil" (e/app* (const "Eq.refl" [one]) opt-v-ty none-v)
      "CljM.V.ventry" (let [[k w r] args
                            kw-false? (= bfalse (whnf-full st (e/app* (const "CljM.kwIs") s k)))]
                        (when kw-false?
                          (when-let [tail-proof (findKw-none-proof st s r)]
                            (eq-trans st (lemma "CljM.findKw_ventry" s k w r) tail-proof))))
      "CljM.dropK" (let [[j y] args]
                     (if (= s (kw-of st j))
                       (lemma "CljM.findKw_dropK_self" s y)
                       (some->> (findKw-none-proof st s y) (lemma "CljM.findKw_dropK_absent" s j y))))
      "CljM.dissocKw" (let [[s2 y] args]
                        (cond (= s s2) (some->> (distinct-proof st y) (lemma "CljM.findKw_dissocKw_self" s y))
                              (kw-differs? st s s2)
                              (when-let [py (findKw-none-proof st s y)]
                                (eq-trans st (lemma "CljM.findKw_dissocKw_other" s s2 y false-refl) py))
                              :else nil))
      "CljM.assocKw" (let [[s2 v y] args]
                       (when (kw-differs? st s s2)
                         (when-let [py (findKw-none-proof st s y)]
                           (eq-trans st (lemma "CljM.findKw_assocKw_other" s s2 v y false-refl) py))))
      "CljM.appendE" (let [[a b] args
                           pa (findKw-none-proof st s a)
                           pb (when pa (findKw-none-proof st s b))]
                       (when pb
                         (eq-trans st (lemma "CljM.findKw_appendE_absent" s a b pa) pb)))
      nil)))

(defn- disjoint-proof
  "A proof of `disjointKw a b = true` (every keyword key of b is absent from a), or nil."
  [st a b]
  (let [b (whnf st b)
        [_ args] (e/get-app-fn-args b)]
    (case (head-name b)
      "CljM.V.vnil" (refl-bool btrue)
      "CljM.V.ventry" (let [[k w r] args
                            s (kw-of st k)]
                        (cond s (when-let [pa (findKw-none-proof st s a)]
                                  (when-let [tail-proof (disjoint-proof st a r)]
                                    (lemma "CljM.disjointKw_ventry_kw" s a w r pa tail-proof)))
                              (non-kw-ctor? st k) (disjoint-proof st a r)
                              :else nil))
      nil)))

(defn- distinct-proof
  "A proof of `distinctKw c = true` (no keyword key repeats in chain c), or nil."
  [st c]
  (let [c (whnf st c)
        [_ args] (e/get-app-fn-args c)]
    (case (head-name c)
      "CljM.V.vnil" (refl-bool btrue)
      "CljM.restOf" (apply lemma "CljM.distinctKw_restOf" args)
      "CljM.dropK" (let [[k y] args] (some->> (distinct-proof st y) (lemma "CljM.distinctKw_dropK" k y)))
      "CljM.assocKw" (let [[s2 v y] args] (some->> (distinct-proof st y) (lemma "CljM.distinctKw_assocKw" s2 v y)))
      "CljM.dissocKw" (let [[s2 y] args] (some->> (distinct-proof st y) (lemma "CljM.distinctKw_dissocKw" s2 y)))
      "CljM.V.ventry" (let [[k w r] args
                            s (kw-of st k)]
                        (cond s (when-let [pf (findKw-none-proof st s r)]
                                  (when-let [tail-proof (distinct-proof st r)]
                                    (lemma "CljM.distinctKw_ventry_kw" s w r pf tail-proof)))
                              (non-kw-ctor? st k) (distinct-proof st r)
                              :else nil))
      "CljM.appendE" (let [[a b] args
                           pa (distinct-proof st a)
                           pb (when pa (distinct-proof st b))
                           pd (when pb (disjoint-proof st a b))]
                       (when pd (lemma "CljM.distinctKw_appendE" a b pa pb pd)))
      nil)))

(defn- findKw-equation
  "A proof of `findKw s x = rhs` stepping the lookup of keyword s past the head of chain x:
  an entry (by rfl), an assoc or dissoc of a keyword, or the drop of one, the same as s or
  another (writ.lean.clj-model.open); or nil."
  [st [s x]]
  (let [x (whnf st x)
        [_ args] (e/get-app-fn-args x)
        false-refl (refl-bool bfalse)]
    (case (head-name x)
      "CljM.V.ventry" (apply lemma "CljM.findKw_ventry" s args)
      "CljM.assocKw" (let [[s2 v c] args]
                       (cond (= s s2) (lemma "CljM.findKw_assocKw_self" s v c)
                             (kw-differs? st s s2) (lemma "CljM.findKw_assocKw_other" s s2 v c false-refl)
                             :else nil))
      "CljM.dissocKw" (let [[s2 c] args]
                        (cond (= s s2) (some->> (distinct-proof st c) (lemma "CljM.findKw_dissocKw_self" s c))
                              (kw-differs? st s s2) (lemma "CljM.findKw_dissocKw_other" s s2 c false-refl)
                              :else nil))
      "CljM.dropK" (let [[j c] args
                         s2 (kw-of st j)]
                     (cond (= s s2) (lemma "CljM.findKw_dropK_self" s c)
                           (and s2 (kw-differs? st s s2)) (lemma "CljM.findKw_dropK_other" s s2 c false-refl)
                           (and (nil? s2) (keq-kw-false? st j s))
                           (lemma "CljM.findKw_dropK_ne" s j c (e/app* (const "Eq.refl" [one]) opt-bool-ty some-false))
                           :else nil))
      "CljM.appendE" (let [[a b] args]
                       (when-let [pa (findKw-none-proof st s a)]
                         (lemma "CljM.findKw_appendE_absent" s a b pa)))
      nil)))

(defn- rest-equation
  "A proof of `blk = rhs`, blk a lookup, assoc or dissoc of key k on an open record's other
  entries (`rest-folded?`), by writ.lean.clj-model.open's lemmas: k absent from them (a key
  the record names), or a keyword (`kw-equation`, `findKw-equation`); or nil."
  [st blk]
  (let [n (head-name blk)
        args (vec (e/get-app-args blk))
        [_ i] (chain-ops n)
        c (whnf st (nth args i))
        [_ [d x :as cargs]] (e/get-app-fn-args c)
        appended? (= "CljM.appendE" (head-name c))
        k (first args)]
    (if (= "CljM.V.ventry" (head-name c))
      ;; a named entry before the others: the op's step, by rfl
      (let [[k2 w t] cargs]
        (case n
          "CljM.find" (lemma "CljM.find_ventry" k k2 w t)
          "CljM.findEC" (lemma "CljM.findEC_ventry" k k2 w t)
          "CljM.assocC" (lemma "CljM.assocC_ventry" k (args 1) k2 w t)
          "CljM.dissocC" (lemma "CljM.dissocC_ventry" k k2 w t)))
     (if-let [h (and (rest-chain? c) (absent st k (if appended? d c)))]
       (case n
         "CljM.find" (if appended? (lemma "CljM.find_appendE" k d x h) h)
         "CljM.findEC" (if appended? (lemma "CljM.findEC_appendE" k d x h) (lemma "CljM.findEC_absent" k c h))
         "CljM.assocC" (if appended?
                         (lemma "CljM.assocC_appendE" k (args 1) d x h)
                         (lemma "CljM.assocC_absent" k (args 1) c h))
         "CljM.dissocC" (if appended?
                          (lemma "CljM.dissocC_appendE" k d x h)
                          (lemma "CljM.dissocC_absent" k c h)))
       (kw-equation st n args c)))))

(defn- by-equation
  "`r = true` from `eq : blk = rhs` and a proof of `r[blk := rhs] = true`: Lean's `eq ▸ p`,
  `@Eq.rec T rhs (fun z _ => r[blk := z] = true) p blk (Eq.symm eq)`."
  [st r blk eq]
  (let [[_ [t lhs rhs]] (e/get-app-fn-args (ktc/whnf (:tc st) (ktc/infer-type (:tc st) eq)))
        z (new-id)
        u (new-id)
        body (eq-bool (replace-term r blk (e/fvar z)) btrue)
        motive (abstract-lam (nm "z") t (abstract-lam (nm "t") (e/app* (const "Eq" [one]) t rhs (e/fvar z)) body u) z)
        p (prove st (replace-term r blk rhs))]
    (e/app* (const "Eq.rec" [lvl/zero one]) t rhs motive p blk
            (e/app* (const "Eq.symm" [one]) t lhs rhs eq))))

(declare split-lookup lookup-key)

(declare split-at rest-step* same-step*)

(def ^:private plain-steps
  "plain's step at a container that may hold an open record's other entries, its recursive
  calls spelled as calls (writ.lean.clj-model.open, by rfl)."
  {"CljM.V.ventry" "CljM.plain_ventry" "CljM.V.vcons" "CljM.plain_vcons" "CljM.V.vumap" "CljM.plain_vumap"
   "CljM.V.vmap" "CljM.plain_vmap" "CljM.V.vvec" "CljM.plain_vvec" "CljM.V.vlist" "CljM.plain_vlist"
   "CljM.V.vset" "CljM.plain_vset" "CljM.V.vrec" "CljM.plain_vrec"})

(defn- findKw-lift
  "A proof of `findKw s c-plain = some v` from `h-lookup : findKw s c-found = some v`, where
  `c-plain` wraps `c-found` in `dropK` layers for keys distinct from `s`; or nil."
  [st s c-plain [c-found h-lookup]]
  (if (ktc/def-eq? (:tc st) c-plain c-found)
    h-lookup
    (let [c-w (whnf st c-plain)]
      (when (= "CljM.dropK" (head-name c-w))
        (let [[_ inner] (e/get-app-args c-w)]
          (when-let [eq-inner (findKw-lift st s inner [c-found h-lookup])]
            (when-let [eq-drop (findKw-equation st [s c-w])]
              (eq-trans st eq-drop eq-inner))))))))

(declare plain-proof)

(defn- opaque-plain-proof
  "A proof of `plain v = true` when local `v` was bound by splitting `findKw s c = some v`
  and `c` (or a `dropK` wrapper of it) is plain (`CljM.plain_findKw`); or nil."
  [st v [s c-found h-lookup]]
  (or (when-let [hp (plain-proof st c-found)]
        (lemma "CljM.plain_findKw" s c-found v hp h-lookup))
      (some (fn [[hf d bval]]
              (when (and (= bval btrue) (= "CljM.plain" (head-name d)))
                (let [c-plain (first (e/get-app-args d))]
                  (when-let [eq (findKw-lift st s c-plain [c-found h-lookup])]
                    (lemma "CljM.plain_findKw" s c-plain v (e/fvar hf) eq)))))
            (:facts st))))

(defn- plain-proof
  "A proof of `plain c = true`, c an open record's other entries (a whnf), from the branch's
  fact that they are plain (the law's premise, writ.lean.clj-model.laws `*plain-rest*`), through
  the ops on them that keep them so (CljM.plain_dropK, _appendE, _assocKw, _dissocKw, _findKw); or nil."
  [st c]
  (let [c (whnf st c)
        [_ args] (e/get-app-fn-args c)
        sub #(plain-proof st %)
        ;; the premise's chain and this one may spell a step of dropAll's recursion apart
        fact (some (fn [[h d v]] (when (and (= v btrue) (= "CljM.plain" (head-name d))
                                            (ktc/def-eq? (:tc st) (first (e/get-app-args d)) c))
                                   (e/fvar h)))
                   (:facts st))]
    (or fact
        (when-let [entry (and (e/fvar? c) (get (:opaque-from st) (e/fvar-id c)))]
          (opaque-plain-proof st c entry))
        (case (head-name c)
          "CljM.dropK" (let [[k y] args] (some->> (sub y) (lemma "CljM.plain_dropK" k y)))
          "CljM.dissocKw" (let [[s2 y] args] (some->> (sub y) (lemma "CljM.plain_dissocKw" s2 y)))
          "CljM.appendE" (let [[a b] args
                               pa (sub a)
                               pb (when pa (sub b))]
                           (when pb (lemma "CljM.plain_appendE" a b pa pb)))
          "CljM.assocKw" (let [[s2 v y] args
                               pv (when-not (on-rest? st v)
                                    (let [p (e/app (const "CljM.plain") v)]
                                      (when (= btrue (whnf-full st p)) (refl-bool btrue))))
                               py (when pv (sub y))]
                           (when py (lemma "CljM.plain_assocKw" s2 v y pv py)))
          "CljM.V.vnil" (refl-bool btrue)
          nil))))

(defn- plain-step
  "The stuck `r` blocked by `blk`, `plain x` of a value that holds an open record's other
  entries: a container stepped (`plain-steps`), the entries themselves plain by the branch's
  premise (`plain-proof`), or else cased, `plain x` the Bool split, its fact the premise of
  the branch where it is true."
  [st r blk]
  (let [x (whnf st (first (e/get-app-args blk)))
        [_ args] (e/get-app-fn-args x)]
    (if-let [step (plain-steps (head-name x))]
      (by-equation st r blk (apply lemma step args))
      (if-let [p (plain-proof st x)]
        (by-equation st r blk p)
        (let [d (e/app (const "CljM.plain") x)]
          (split-at st (replace-term r blk d) d))))))

(defn- spine
  "x, a value that holds an open record's other entries, with its chain in whnf down to
  them, and each op on them (a keyword's assoc or dissoc) over a chain in whnf: defeq x."
  [st x]
  (let [x (whnf st x)
        [h args] (e/get-app-fn-args x)
        at (fn [i] (apply e/app* h (update (vec args) i #(spine st %))))]
    (case (head-name x)
      ("CljM.V.vumap" "CljM.V.vmap" "CljM.V.vrec") (at (dec (count args)))
      "CljM.V.ventry" (at 2)
      "CljM.V.vcons" (at 1)
      ("CljM.assocKw" "CljM.dissocKw") (at (dec (count args)))
      x)))

(def ^:private kw-cancels
  "An op on a keyword over the same op or its assoc, which the one outside undoes:
  [outer inner lemma] (writ.lean.clj-model.open)."
  [["CljM.dissocKw" "CljM.assocKw" "CljM.dissocKw_assocKw"]
   ["CljM.assocKw" "CljM.assocKw" "CljM.assocKw_assocKw"]])

(defn- kw-cancel
  "[sub eq] for the first subterm of x, `dissocKw s (assocKw s v c)` or `assocKw s w (assocKw
  s v c)`, and its equation to the op on c alone; or nil."
  [x]
  (let [hit (volatile! nil)]
    (k/replace x (fn [y _] (or @hit (not (e/has-fvar-flag y))))
               (fn [y _]
                 (let [[_ args] (e/get-app-fn-args y)
                       c (last args)]
                   (when-let [l (some (fn [[o i l]] (when (and (= o (head-name y)) (= i (head-name c))
                                                              (= (first args) (first (e/get-app-args c))))
                                                     l))
                                      kw-cancels)]
                     (let [[s2 v c2] (e/get-app-args c)]
                       (vreset! hit [y (if (= "CljM.dissocKw" (head-name y))
                                         (lemma l s2 v c2)
                                         (lemma l s2 v (second args) c2))])
                       y)))))
    @hit))

(defn- same-step
  "The stuck `r` blocked by `blk`, `sameId a b` of values that hold an open record's other
  entries: each with its chain in whnf (`spine`), a keyword put in and taken out again, or put
  in twice, the one op (`kw-cancel`); then true when a and b are one term (defeq) and a is
  plain (CljM.sameId_self, its plainness proved as any branch, by `prove`); else the Bool
  split, as any (its true branch the law's same at once, its false one the model's same,
  CljM.sameV)."
  [st r blk]
  (let [[a b] (map #(spine st %) (e/get-app-args blk))
        blk' (e/app* (const "CljM.sameId") a b)
        r (replace-term r blk blk')
        blk blk'
        cancel (or (kw-cancel a) (kw-cancel b))]
    (if-let [[sub eq] cancel]
      (by-equation st r sub eq)
      (same-step* st r blk a b))))

(defn- same-step*
  [st r blk a b]
  (let [steps @(:steps st)
        pf (when (ktc/def-eq? (:tc st) a b)
             (try (prove st (e/app (const "CljM.plain") a))
                  (catch clojure.lang.ExceptionInfo t
                    (when (config/budget-error? t) (throw t))
                    ;; the branches a failed try took are not the proof's
                    (reset! (:steps st) steps)
                    nil)))]
    (if pf
      (by-equation st r blk (lemma "CljM.sameId_self" a pf))
      (split-at st r blk))))

(defn- rest-step
  "The stuck `r` blocked by `blk` on an open record's other entries: rewritten by
  writ.lean.clj-model.open's lemmas where blk is a lookup, assoc or dissoc of a key the
  record names or of a keyword; a lookup of a keyword they may hold or not, cased
  (`split-lookup`); whether values that hold them are plain (`plain-step`); else refused
  (`fail-rest!`)."
  [st r blk]
  (let [n (head-name blk)]
    (if (= "CljM.plain" n)
      (plain-step st r blk)
      (rest-step* st r blk n))))

(defn- rest-step*
  "rest-step of a lookup, assoc or dissoc, blk's head `n`."
  [st r blk n]
  (if-let [eq (cond (chain-ops n) (rest-equation st blk)
                    (= "CljM.findKw" n) (findKw-equation st (e/get-app-args blk)))]
    (by-equation st r blk eq)
    (if (= "CljM.findKw" n)
      (if-let [h (get (:lookups st) (lookup-key st (e/get-app-args blk)))]
        (by-equation st r blk h)
        (split-lookup st r blk))
      (fail-rest! (str "at " n)))))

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

(defn- add-local
  "st with the local `id : ty` a field of a cased parameter: a Bool one split as a parameter
  is, a `CljM.V` one an open record's other entries (`rest-ids`), or, `any` :any, a value of
  Any, which the search may case (`:anys`); :part, a part of one, which it does not: casing
  every part of a value 19 ways ran a law the model does not decide past its budget."
  [st id n ty & [any]]
  (ktc/add-local! (:tc st) id n ty)
  (cond-> (-> st
              (update :lctx red/lctx-add-local id n ty)
              (update :params conj [id n ty]))
    (= ty bool-ty) (update :bools conj id)
    (and (= ty (const "CljM.V")) (nil? any)) (update :rest conj id)
    (and (= ty (const "CljM.V")) (= :any any)) (update :anys conj id)))

(defn- caseable
  "The inductive (\"Option\", \"Prod\", \"List\", \"CljM.AnyV\", or \"CljM.V\" of a part of a
  value of Any) of local x the search may case, its type's head and args, or nil. A list's
  tail is not cased (that is induction, the script's), nor an open record's other entries."
  [st x]
  (when (and (e/fvar? x) (not (contains? (:tails st) (e/fvar-id x))))
    (let [ty (try (ktc/whnf (:tc st) (ktc/infer-type (:tc st) x)) (catch Throwable _ nil))
          [h args] (some-> ty e/get-app-fn-args)]
      (when (and h (e/const? h))
        (when-let [i (#{"Option" "Prod" "List" "CljM.AnyV" "CljM.V"} (name/->string (e/const-name h)))]
          (when (or (not= "CljM.V" i) (contains? (:anys st) (e/fvar-id x)))
            [i ty h args]))))))

(declare split-local)

(defn- prove-flat
  "`prove`, the Prod locals `prods` cased into their parts first: a record's value codec is a
  Prod whose last part is its other entries, which the search knows only as a local."
  [st lhs prods]
  (if-let [[p & more] (seq prods)]
    (split-local st lhs (caseable st p) p more)
    (prove st lhs)))

(def ^:private v-ctors
  "The constructors of `CljM.V` and their fields' types, in order."
  (mapv (fn [[c fs]] [(str "CljM.V." c) (mapv (fn [[_ t]] (const (str t))) fs)]) m/ctors))

(defn- split-local-body
  "Prove one branch of `split-local`, re-binding the reverted lookup equation when casing an
  opaque value obtained from `findKw`."
  [st {:keys [body id opaque-hyp prods]} v]
  (if opaque-hyp
    (let [[k hty] opaque-hyp
          hid (new-id)
          hty' (e/instantiate1 (e/abstract1 hty id) v)
          h-expr (e/fvar hid)
          _ (ktc/add-local! (:tc st) hid (nm "h") hty')
          st (-> st
                 (update :lctx red/lctx-add-local hid (nm "h") hty')
                 (update :lookups assoc k h-expr)
                 (assoc :from-opaque true))]
      (abstract-lam (nm "h") hty' (prove-flat st (e/instantiate1 body v) prods) hid))
    (prove-flat st (e/instantiate1 body v) prods)))

(defn- split-local
  "`I.casesOn` on the local `x` of an Option, Prod or List type that blocks `r` (a record's
  value codec matches its Opt fields, a collection its elements), or of a value of Any
  (`CljM.AnyV`, then the `CljM.V` in it, each of its constructors, its fields parts of it,
  not cased again): each branch the search with x the constructor of fresh locals, as
  split-bool does a Bool parameter, a Prod among them cased at once, and then the Prod
  locals `prods`. A Prod has one case, its parts."
  [st r [i ty h targs] x & [prods]]
  (let [id (e/fvar-id x)
        lv (e/const-levels h)
        any ({"CljM.AnyV" :any "CljM.V" :part} i)
        opaque-entry (when (= "CljM.V" i) (get (:opaque-from st) id))
        opaque-hyp (when opaque-entry
                     [(nth opaque-entry 3) (ktc/infer-type (:tc st) (nth opaque-entry 2))])
        goal-ty (if opaque-hyp
                  (e/arrow (second opaque-hyp) (eq-bool r btrue))
                  (eq-bool r btrue))
        motive (e/lam (nm "z") ty (e/abstract1 goal-ty id) :default)
        body (e/abstract1 r id)
        branch (fn [ctor fields & [tail]]
                 (let [fs (mapv (fn [t] [(new-id) t]) fields)
                       st (reduce (fn [s [fid t]] (add-local s fid (nm "y") t any)) st fs)
                       st (cond-> st tail (update :tails conj (first (peek fs))))
                       v (apply e/app* (const ctor lv) (concat targs (map (comp e/fvar first) fs)))
                       more (concat (keep (fn [[fid t]] (when (= "Prod" (head-name t)) (e/fvar fid))) fs) prods)
                       pf (split-local-body st {:body body :id id :opaque-hyp opaque-hyp :prods more} v)]
                   (reduce (fn [acc [fid t]] (abstract-lam (nm "y") t acc fid)) pf (rseq fs))))
        cases (fn [& minors]
                (let [pf (apply e/app* (const (str i ".casesOn") (cons lvl/zero lv))
                                (concat targs [motive x] minors))]
                  (if opaque-entry (e/app pf (nth opaque-entry 2)) pf)))]
    (case i
      "Option" (cases (branch "Option.none" []) (branch "Option.some" [(first targs)]))
      "Prod" (cases (branch "Prod.mk" targs))
      "List" (cases (branch "List.nil" []) (branch "List.cons" [(first targs) ty] true))
      "CljM.AnyV" (cases (branch "CljM.AnyV.mk" [(const "CljM.V")]))
      "CljM.V" (apply cases (map (fn [[c fs]] (branch c fs)) v-ctors)))))

(defn- lookup-key
  "What identifies a lookup `findKw s x` among a branch's: s and x's whnf, which another
  spelling of the same chain shares."
  [st [s x]]
  [s (whnf st x)])

(defn- split-lookup
  "`Option.casesOn` on `t`, a lookup of a keyword among an open record's other entries
  (`findKw`) that blocks `r`: they may hold it or not, so each case is proved, keeping its
  equation (`h : t = none`, `h : t = some y`), with which a later lookup of the key is
  rewritten (`:lookups`), as Lean's `cases h : t` does; the value in the second a fresh
  local (`:opaque` and top-level caseable via `:anys`, its fields `:part`), no part of the
  record's chain."
  [st r t]
  (let [ty (ktc/whnf (:tc st) (ktc/infer-type (:tc st) t))
        [h [targ]] (e/get-app-fn-args ty)
        lv (e/const-levels h)
        z (new-id)
        eq-to (fn [v] (e/app* (const "Eq" [one]) ty t v))
        motive (e/lam (nm "z") ty (e/abstract1 (e/arrow (eq-to (e/fvar z)) (eq-bool (replace-term r t (e/fvar z)) btrue)) z) :default)
        targs (e/get-app-args t)
        k (lookup-key st targs)
        branch (fn [st v & [y-id]]
                 (let [hid (new-id)
                       hty (eq-to v)
                       h-expr (e/fvar hid)
                       _ (ktc/add-local! (:tc st) hid (nm "h") hty)
                       st (cond-> (-> st
                                      (update :lctx red/lctx-add-local hid (nm "h") hty)
                                      (update :lookups assoc k h-expr))
                            y-id (update :opaque-from assoc y-id [(first targs) (second targs) h-expr k]))]
                   (abstract-lam (nm "h") hty (prove st (replace-term r t v)) hid)))
        y (new-id)
        _ (ktc/add-local! (:tc st) y (nm "y") targ)
        st-y (-> st
                 (update :lctx red/lctx-add-local y (nm "y") targ)
                 (update :params conj [y (nm "y") targ])
                 (update :opaque conj y)
                 (update :anys conj y))
        none-pf (branch st (e/app (const "Option.none" lv) targ))
        some-pf (abstract-lam (nm "y") targ (branch st-y (e/app* (const "Option.some" lv) targ (e/fvar y)) y) y)]
    (e/app (e/app* (const "Option.casesOn" (cons lvl/zero lv)) targ motive t none-pf some-pf)
           (e/app* (const "Eq.refl" [one]) ty t))))

(defn- prove-stuck
  "Handle a stuck whnf `r` (exposed to `[r blk bs]`) for `lhs` in branch `st`. Returns
  `[:reduced x]` when a decision reduced in place, else `[:proof pf]`."
  [st lhs [r blk bs]]
  (cond
    (and (e/fvar? blk) (contains? (:bools st) (e/fvar-id blk))) [:proof (split-bool st r blk)]
    (same-folded? blk) [:proof (same-step st r blk)]
    ;; an open record's other entries: a lemma, or no proof
    (or (rest-folded? st blk) (rest-chain? blk)) [:proof (rest-step st r blk)]
    (and (on-rest? st blk) (not (decide-app? blk))) (fail-rest! "on a match")
    (decide-app? blk) (at-decision st r blk)
    ;; a match on a local of an Option, Prod or List: its cases
    ;; (lhs, not its whnf: an op its reduction unfolded is folded again where the
    ;; case makes an open record's other entries a local)
    (caseable st blk) [:proof (split-local st lhs (caseable st blk) blk)]
    ;; stuck on something else (a match on a parameter of another type): the
    ;; innermost Bool on the way to it
    (and bs (bool-in st bs)) [:proof (split-bool st r (bool-in st bs))]
    (and bs (seq (fvar-ids bs))) [:proof (split-at st r bs)]
    ;; a value read from the other entries, which nothing here knows
    (or (:from-opaque st) (some (:opaque st) (fvar-ids blk))) (fail-rest! "on a value one of them holds")
    :else (fail! "stuck on no Bool")))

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
      (let [[k x] (prove-stuck st lhs (expose st r))]
        (if (= :reduced k) (recur (whnf st x)) x)))))

(defn proof
  "A proof term of `goal` (`∀ p…, lhs = true`, closed) by reduction and splits (see the
  namespace doc), or a throw.  opts: :steps, the most branches (default `max-steps`);
  :deadline, a System/nanoTime past which it gives up (default config/*deadline*)."
  [env goal & [{:keys [steps deadline] :or {steps max-steps}}]]
  (config/with-deadline deadline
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
                    :tails #{}
                    :facts []
                    :steps (atom steps)
                    ;; the locals have no values, and a branch's hypotheses only add locals
                    :cache (java.util.HashMap.)
                    :full-cache (java.util.HashMap.)
                    :omega-cache (atom {})
                    :opaque #{}
                    :opaque-from {}
                    :anys #{}
                    :lookups {}
                    ;; no open record, nothing for `rest-folded?` to look at
                    :rest (rest-ids params)}
                ;; a Prod parameter (a value codec's) in its parts from the start
                body (prove-flat st (nth args 1) (keep (fn [[id _ ty]] (when (= "Prod" (head-name ty)) (e/fvar id))) params))]
            (reduce (fn [acc [id n ty]] (abstract-lam n ty acc id)) body (rseq params))))))))

(defn check-split-conforms!
  "Admit `f.conforms` with a `proof` the kernel checks; mark f :proved. Throws when no proof is
   found or the kernel rejects it. Optional `opts` map forwards `:steps` / `:deadline` to `proof`."
  [f & [opts]]
  (let [{:keys [pairs statement] :as i} (b/info f)
        goal (:type-ansatz (a/elab-signature (a/env) pairs statement))
        p (proof (a/env) goal (merge {:deadline config/*deadline*} opts))]
    (swap! state/lean-env env/check-constant (env/mk-thm (name/from-string (str f ".conforms")) [] goal p))
    (reset! (:status i) :proved)
    :proved))

