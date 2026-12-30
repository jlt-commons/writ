(ns writ.lean.clj-model.total-terms
  "The terms `clj_model_total` (writ.lean.clj-model.total) reads and builds: constants, the
   shapes of its goals' conditions, and the fuel and operands of an `=` it steps. Pure: none
   reads a proof state."
  (:require [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]))

(defn- nm [s] (name/from-string s))

(defn const ([s] (e/const' (nm s) [])) ([s ls] (e/const' (nm s) ls)))

(def one (lvl/succ lvl/zero))

(def bool-ty (const "Bool"))

(def btrue (const "Bool.true"))

(def bfalse (const "Bool.false"))

(def V (const "CljM.V"))

(def vnil (const "CljM.V.vnil"))

(defn head-name [x]
  (let [h (e/get-app-fn x)] (when (e/const? h) (name/->string (e/const-name h)))))

(defn args [x] (vec (e/get-app-args x)))

(defn eqb [a b] (e/app* (const "Eq" [one]) bool-ty a b))

(defn refl [b] (e/app* (const "Eq.refl" [one]) bool-ty b))

(defn option [t] (e/app (const "Option" [lvl/zero]) t))

(defn beta
  "x with its head applications of lambdas reduced."
  [x]
  (let [[h as] (e/get-app-fn-args x)]
    (if (and (e/lam? h) (seq as))
      (recur (apply e/app* (e/instantiate1 (e/lam-body h) (first as)) (rest as)))
      x)))

(defn int-lit [x]
  (when (= "OfNat.ofNat" (head-name x))
    (let [a (second (args x))] (when (e/lit-nat? a) (e/lit-nat-val a)))))

(def nat (const "Nat"))

(defn nat-lit
  "Nat numeral k as elaboration writes it."
  [k]
  (e/app* (const "OfNat.ofNat" [lvl/zero]) nat (e/lit-nat k) (e/app (const "instOfNatNat") (e/lit-nat k))))

(defn nat-val
  "The value of a Nat numeral x, or nil."
  [x]
  (cond (e/lit-nat? x) (e/lit-nat-val x)
        (= "OfNat.ofNat" (head-name x)) (let [a (second (args x))] (when (e/lit-nat? a) (e/lit-nat-val a)))))

(defn nat-lt "`a < b` of Nats." [a b] (e/app* (const "LT.lt" [lvl/zero]) nat (const "instLTNat") a b))

(defn nat-le "`a ≤ b` of Nats." [a b] (e/app* (const "LE.le" [lvl/zero]) nat (const "instLENat") a b))

(defn nat-add "`x + k` of Nats." [x k]
  (e/app* (const "HAdd.hAdd" [lvl/zero lvl/zero lvl/zero]) nat nat nat
          (e/app* (const "instHAdd" [lvl/zero]) nat (const "instAddNat")) x k))

(defn len "`List.length ys` of a list of values." [ys] (e/app* (const "List.length" [lvl/zero]) V ys))

(defn fuel-bound
  "[k sizes]: a numeral k that Nat expression x is at least, reading each `CljM.size v` in it as
   1 (`CljM.size_pos`) and any other term as 0, and those sizes."
  [x]
  (if-let [v (nat-val x)]
    [v #{}]
    (let [[p q] (take-last 2 (args x))]
      (case (head-name x)
        "HAdd.hAdd" (let [[a sa] (fuel-bound p) [b sb] (fuel-bound q)] [(+ a b) (into sa sb)])
        "HMul.hMul" (let [[a sa] (fuel-bound p) [b sb] (fuel-bound q)] [(* a b) (into sa sb)])
        "Nat.succ" (let [[a sa] (fuel-bound (last (args x)))] [(inc a) sa])
        "CljM.size" (if (e/has-loose-bvars? x) [0 #{}] [1 #{x}])
        [0 #{}]))))

(defn sizes-in
  "The closed `CljM.size v` in x, outside any binder."
  [x]
  (cond (and (= "CljM.size" (head-name x)) (not (e/has-loose-bvars? x))) #{x}
        (e/app? x) (into (sizes-in (e/app-fn x)) (sizes-in (e/app-arg x)))
        :else #{}))

(defn fuel-stepped?
  "Is fuel x a term plus a numeral, which unfolding an eqF on it reduces at once?"
  [x]
  (and (= "HAdd.hAdd" (head-name x)) (some-> (nat-val (last (args x))) pos?)))

(defn own-fuel?
  "Is fuel x one by-eqF made, its local (CljM.ans_fuel's n) plus a numeral?"
  [x]
  (and (fuel-stepped? x) (e/fvar? (first (take-last 2 (args x))))))

(def ^:private proj-arms
  "A field read -> the constructors it reads a field of, and which."
  {"CljM.items" {"CljM.V.vlist" 0 "CljM.V.vlseq" 1 "CljM.V.vvec" 0 "CljM.V.vmap" 0 "CljM.V.vset" 0 "CljM.V.vumap" 0}
   "CljM.hd" {"CljM.V.vcons" 0 "CljM.V.ventry" 0}
   "CljM.tl" {"CljM.V.vcons" 1 "CljM.V.ventry" 2}
   "CljM.ev" {"CljM.V.ventry" 1}})

(defn proj-reduce
  "x with a field read of a constructor at its head (`CljM.items (vumap e)` as e, `CljM.hd`,
   `CljM.tl`, `CljM.ev`; vnil of a constructor without that field), while there is one: one
   match step each, definitionally equal. eqF's steps read b's entries through these, and a
   step lemma, or `CljM.eqF_chain_set`, needs the constructor itself."
  [x]
  (let [arms (get proj-arms (head-name x))
        [y] (when arms (args x))]
    (if (and arms (= 1 (count (args x))) (.startsWith (str (head-name y)) "CljM.V."))
      (if-let [i (get arms (head-name y))] (recur (nth (args y) i)) vnil)
      x)))

(def eqF-steps
  "[mode, a's constructor, b's constructor (nil: any)] -> the lemma that steps an eqF of that
   shape at fuel n + 1, and which of a's and b's fields (in order, :a and :b for the values
   themselves) it takes after n."
  {[0 "CljM.V.vumap" nil] ["CljM.eqF_umap0" [:a0 :b]]
   [1 "CljM.V.ventry" nil] ["CljM.eqF_sub_entry" [:a0 :a1 :a2 :b]]
   [1 "CljM.V.vnil" nil] ["CljM.eqF_sub_nil" [:b]]
   [2 nil "CljM.V.ventry"] ["CljM.eqF_mem_entry" [:a :b0 :b1 :b2]]
   [2 nil "CljM.V.vnil"] ["CljM.eqF_mem_nil" [:a]]
   [0 "CljM.V.vvec" nil] ["CljM.eqF_vec0" [:a0 :b]]
   [3 "CljM.V.vkw" nil] ["CljM.eqF_kw3" [:a0 :b]]
   [0 "CljM.V.vlong" nil] ["CljM.eqF_long0" [:a0 :b]]})

(defn toNat-ofNat
  "x with each `Int.toNat (Int.ofNat k)` outside a binder as k (definitionally equal: an index
   that went through an Int, as assoc-in's)."
  [x]
  (cond (and (= "Int.toNat" (head-name x)) (= 1 (count (args x))) (= "Int.ofNat" (head-name (first (args x)))))
        (first (args (first (args x))))
        (e/app? x) (let [f (toNat-ofNat (e/app-fn x)) a (toNat-ofNat (e/app-arg x))]
                     (if (and (identical? f (e/app-fn x)) (identical? a (e/app-arg x))) x (e/app f a)))
        :else x))

(defn uncomp
  "x with each `Function.comp f g a` applied outside a binder as `f (g a)`, and the applications
   of lambdas that leaves reduced (definitionally equal to x)."
  [x]
  (if (e/app? x)
    (let [[h as] (e/get-app-fn-args x)
          as (mapv uncomp as)]
      (cond (and (= "Function.comp" (head-name x)) (>= (count as) 6))
            (let [[_ _ _ f g a & more] as]
              (uncomp (apply e/app* (e/app f (e/app g a)) more)))
            (e/lam? h) (uncomp (beta (apply e/app* h as)))
            :else (apply e/app* h as)))
    x))

(defn heads-of
  "The list parameters l (locals) whose first element x reads, `List.head? l` or
   `CljM.idx l 0`, of l or of `List.map f l`, outside any binder."
  [x]
  (letfn [(list-of [l] (let [l (if (= "List.map" (head-name l)) (last (args l)) l)]
                         (when (e/fvar? l) (e/fvar-id l))))
          (go [x acc]
            (cond (and (= "List.head?" (head-name x)) (not (e/has-loose-bvars? x)))
                  (if-let [l (list-of (last (args x)))] (conj acc l) acc)
                  ;; the element at 0 as `CljM.eqF_chain_set` reads it
                  (and (= "CljM.idx" (head-name x)) (= 3 (count (args x))) (= 0 (nat-val (last (args x))))
                       (not (e/has-loose-bvars? x)))
                  (if-let [l (list-of (second (args x)))] (conj acc l) acc)
                  (e/app? x) (go (e/app-arg x) (go (e/app-fn x) acc))
                  :else acc))]
    (go x #{})))

(defn- head-facts
  "[s b] of each fact in lctx `CljM.kwEqB s x = b` (b true or false), x reading list l's head;
   s nil for any other Bool fact on it (`CljM.truthy x = b`)."
  [lctx l]
  (keep (fn [[_ d]]
          (let [t (:type d)]
            (when (and (= :local (:tag d)) (= "Eq" (head-name t))
                       (#{"Bool.false" "Bool.true"} (head-name (last (args t))))
                       (contains? (heads-of (second (args t))) l))
              (let [x (second (args t))]
                [(when (= "CljM.kwEqB" (head-name x)) (first (args x)))
                 (= "Bool.true" (head-name (last (args t))))]))))
        lctx))

(defn head-clash?
  "Do the facts on list l's head contradict one another, whatever the head is: two literals it
   equals, a literal it both equals and does not, or two it equals neither of (a choice of two:
   a colour); or, its head no literal compared, a Bool fact on it to case on?"
  [lctx l]
  (let [fs (head-facts lctx l)
        kw (filter first fs)
        yes (set (map first (filter second kw)))
        no (set (map first (remove second kw)))]
    (if (seq kw)
      (or (< 1 (count yes)) (some no yes) (and (empty? yes) (< 1 (count no))))
      (boolean (seq fs)))))

(defn mentions-term? [x t]
  (or (= x t)
      (and (e/app? x) (or (mentions-term? (e/app-fn x) t) (mentions-term? (e/app-arg x) t)))
      (and (e/forall? x) (or (mentions-term? (e/forall-type x) t) (mentions-term? (e/forall-body x) t)))))

(defn- idx-facts
  "[s b] of each fact in lctx `CljM.kwEqB s x = b` (b true or false), x mentioning `o`."
  [lctx o]
  (keep (fn [[_ d]]
          (let [t (:type d)]
            (when (and (= :local (:tag d)) (= "Eq" (head-name t))
                       (#{"Bool.false" "Bool.true"} (head-name (last (args t)))))
              (let [x (second (args t))]
                (when (and (= "CljM.kwEqB" (head-name x)) (mentions-term? x o))
                  [(first (args x)) (= "Bool.true" (head-name (last (args t))))])))))
        lctx))

(defn idx-clash?
  "Do the `CljM.kwEqB` facts in lctx on enum element read `o` (`CljM.idx α l k`) contradict
   one another: two literals it equals, a literal it both equals and does not, or all
   `ctor-count` literals of its enum ruled out?"
  [lctx o ctor-count]
  (let [fs (idx-facts lctx o)
        yes (set (map first (filter second fs)))
        no (set (map first (remove second fs)))]
    (boolean (or (< 1 (count yes))
                 (some no yes)
                 (and (empty? yes) (>= (count no) ctor-count))))))

(defn unboxed
  "c without the `CljM.truthy (CljM.V.vbool _)` around it: a Bool condition boxed as a value."
  [c]
  (if (and (= "CljM.truthy" (head-name c)) (= "CljM.V.vbool" (head-name (first (args c)))))
    (recur (first (args (first (args c)))))
    c))

(defn every-value?
  "Is c, an `every-answers?` condition, the truthiness of each element's answer (every?'s
   value, `CljM.allL_total`) rather than that each answers? That one may be false: rank's
   all-white of the next state is, where only white-above held before (writ-c7d.156), so it
   is tried, and split on when it fails, not required."
  [c]
  (let [q (last (args (unboxed c)))]
    (and (e/lam? q) (= "CljM.truthy" (head-name (e/lam-body q))))))

(defn every-answers?
  "Is c `List.all l q` with q an element's answer or its truthiness: the condition
   `CljM.allL_split` (every?, writ.lean.clj-model.lists) puts on an element function simp did
   not settle? Its other branch (`CljM.allLx`) can only be refuted, which takes the proof
   that c holds, so c is proved, splits and all, rather than split on."
  [c]
  (let [c (unboxed c)]
    (and (= "List.all" (head-name c))
         (let [q (last (args c))]
           (and (e/lam? q)
                (let [b (e/lam-body q)]
                  (or (= "Option.isSome" (head-name b))
                      (and (= "CljM.truthy" (head-name b)) (= "Option.getD" (head-name (first (args b))))))))))))

(defn list-all?
  "Is c (under `truthy (vbool _)`) `List.all l q`: every?, whose false branch is refuted only by
   the proof that it holds?"
  [c]
  (= "List.all" (head-name (unboxed c))))

(defn list-any?
  "Is c (under `truthy (vbool _)`) the truthiness of some's answer, `truthy (firstTruthy _)`?"
  [c]
  (let [c (unboxed c)]
    (and (= "CljM.truthy" (head-name c)) (= "CljM.firstTruthy" (head-name (first (args c)))))))

(defn no-answer?
  "Is a branch that cannot answer: `none`, or a bind of it?"
  [a]
  (case (head-name a)
    "Option.none" true
    "Option.bind" (no-answer? (nth (args a) 2))
    false))

(defn no-fact-goal?
  "Does omega read no fact from goal ty: an equation of an inductive type other than Nat and
   Int (a Bool, a value, a literal of a law's enum), not the `Nat.ble`/`Nat.blt` equation its
   frontend bridges to an order, or `Int.le`/`Int.lt` (or its negation) as such? omega on such a goal is its `decide` and `assumption` fast
   paths, else the search on the hypotheses alone, which is omega on False in that context
   (writ.lean.tactic.omega.frontend: negate-goal adds nothing for the carrier, and the
   by_contra hypothesis it introduces splits into nothing and False)."
  [env ty]
  (case (head-name ty)
    "Eq" (let [[α l] (args ty)]
           (and (e/const? α)
                (not (#{"Nat" "Int"} (head-name α)))
                (= :induct (:kind (env/lookup env (e/const-name α))))
                (not (#{"Nat.ble" "Nat.blt"} (head-name l)))))
    ;; Int's order unfolded past `≤` (what `decide` of a comparison holds): its frontend reads
    ;; `LE.le`/`LT.lt`, and these reduce to `Int.NonNeg`, no fact either way
    ("Int.le" "Int.lt") (= 2 (count (args ty)))
    "Not" (let [[p] (args ty)] (and (#{"Int.le" "Int.lt"} (head-name p)) (= 2 (count (args p)))))
    false))

(defn closed-idx
  "The distinct closed `CljM.idx α l k` in x, outside any binder."
  [x]
  (letfn [(go [x acc]
            (cond (and (= "CljM.idx" (head-name x)) (= 3 (count (args x))) (not (e/has-loose-bvars? x))) (conj acc x)
                  (e/app? x) (go (e/app-arg x) (go (e/app-fn x) acc))
                  :else acc))]
    (go x #{})))

(defn cond-atom
  "The first operand of a Bool `and` c that is not a literal (c itself when it is no `and`)."
  [c]
  (if (= "Bool.and" (head-name c))
    (let [[x y] (args c)] (if (#{"Bool.true" "Bool.false"} (head-name x)) (recur y) (recur x)))
    c))

(defn open-conds
  "The conditions of the outermost `Bool.rec`s in x not yet decided (their major no
   constructor, outside any binder), each as `cond-atom` has it."
  [x]
  (letfn [(go [x acc]
            (cond (and (= "Bool.rec" (head-name x)) (= 4 (count (args x))))
                  (let [[_ a b c] (args x)]
                    (if (and (not (#{"Bool.true" "Bool.false"} (head-name c))) (not (e/has-loose-bvars? c)))
                      (conj acc (cond-atom c))
                      (go b (go a acc))))
                  (e/forall? x) (go (e/forall-body x) (go (e/forall-type x) acc))
                  (e/app? x) (go (e/app-arg x) (go (e/app-fn x) acc))
                  :else acc))]
    (go x [])))

(defn zero-index?
  "Is Nat local k one the context says is 0 (`0 = ↑k`, `k = 0`)? Stated at k, an every? says
   what it says at 0, which `refute-at-index` tries first (writ-c7d.156: fair:initiate-probe
   failed each such k after 0, ~70k heartbeats a time, at the token's node with tpos = 0)."
  [lctx k]
  (and (e/fvar? k)
       (let [k? (fn [x] (or (= x k) (and (= "Nat.cast" (head-name x)) (= k (last (args x))))))
             z? (fn [x] (or (= 0 (int-lit x)) (= 0 (nat-val x))))]
         (some (fn [[_ d]]
                 (when (and (= :local (:tag d)) (= "Eq" (head-name (:type d))))
                   (let [[_ a b] (args (:type d))]
                     (or (and (z? a) (k? b)) (and (k? a) (z? b))))))
               lctx))))

(defn reads-witness?
  "Does a hypothesis besides `hq` (the every? at the index, reduced) read an element `hq`
   reads? When none does, what hq says of that element contradicts nothing on the path, and
   the cases `case-out` takes on it only fail (writ-c7d.156). A context without `hq`, or an
   hq that reads no element, is not judged."
  [lctx]
  (let [locals (filter (fn [[_ d]] (= :local (:tag d))) lctx)
        [hq others] ((juxt filter remove) (fn [[_ d]] (= "hq" (str (:name d)))) locals)
        os (some-> (first hq) val :type closed-idx)]
    (or (empty? hq) (empty? os)
        (boolean (some (fn [[_ d]] (some os (closed-idx (:type d)))) others)))))

(defn cased-at?
  "Is there a hypothesis `CljM.idx l k = _`, a case taken on the element at index k?"
  [lctx k]
  (let [k0 (nat-val k)]
    (some (fn [[_ d]]
            (when (and (= :local (:tag d)) (= "Eq" (head-name (:type d))))
              (let [o (second (args (:type d)))]
                (when (and (= "CljM.idx" (head-name o)) (= 3 (count (args o))))
                  (let [i (last (args o))] (or (= i k) (and k0 (= k0 (nat-val i)))))))))
          lctx)))

(defn strip-names
  "Normalize binder names in Lean expression `x` to `\"_\"` so alpha-equivalent closed goals
   share proof cache entries."
  [x]
  (let [memo (java.util.IdentityHashMap.)]
    (letfn [(go [y]
              (if-let [r (.get memo y)]
                r
                (let [r (case (e/tag y)
                          :app (let [f (go (e/app-fn y)) a (go (e/app-arg y))]
                                 (if (and (identical? f (e/app-fn y)) (identical? a (e/app-arg y))) y (e/app f a)))
                          :lam (e/lam "_" (go (e/lam-type y)) (go (e/lam-body y)) (e/lam-info y))
                          :forall (e/forall' "_" (go (e/forall-type y)) (go (e/forall-body y)) (e/forall-info y))
                          :let (e/update-let y (go (e/let-type y)) (go (e/let-value y)) (go (e/let-body y)))
                          :mdata (e/mdata (e/mdata-data y) (go (e/mdata-expr y)))
                          :proj (e/proj (e/proj-type-name y) (e/proj-idx y) (go (e/proj-struct y)))
                          y)]
                  (.put memo y r)
                  r)))]
      (go x))))

(defn find-cond
  "The first `if` on a Bool (`Bool.rec` with a constant motive) strictly inside t, outside any
   binder, or nil."
  [t]
  (letfn [(go [x top?]
            (cond (and (not top?) (= "Bool.rec" (head-name x)) (= 4 (count (args x)))
                       (not (e/has-loose-bvars? x))
                       (not (e/has-loose-bvars? (e/lam-body (first (args x))))))
                  x
                  (e/app? x) (or (go (e/app-fn x) true) (go (e/app-arg x) false))
                  :else nil))]
    (go t true)))

(defn find-idx
  "The first `CljM.idx` application in t outside any binder, or nil."
  [t]
  (cond (= "CljM.idx" (head-name t)) (when-not (e/has-loose-bvars? t) t)
        (e/app? t) (or (find-idx (e/app-fn t)) (find-idx (e/app-arg t)))
        :else nil))

(defn enum?
  "Is t an inductive all of whose constructors take nothing (a choice of literals)?"
  [env t]
  (when (e/const? t)
    (let [ci (env/lookup env (e/const-name t))]
      (and ci (= :induct (:kind ci)) (seq (:ctors ci))
           (every? #(not= :forall (e/tag (:type (env/lookup env %)))) (:ctors ci))))))

(defn range0?
  "Is lst `CljM.rangeL 0 1 n`?"
  [lst]
  (and (= "CljM.rangeL" (head-name lst))
       (let [[i s] (args lst)] (and (= 0 (int-lit i)) (= 1 (int-lit s))))))

(defn range0-all
  "[n p b] for ty `List.all (CljM.rangeL 0 1 n) p = b` (b true or false), else nil."
  [ty]
  (when (= "Eq" (head-name ty))
    (let [[_ l r] (args ty)]
      (when (and (= "List.all" (head-name l)) (#{"Bool.true" "Bool.false"} (head-name r)))
        (let [[_ xs p] (args l)]
          (when (range0? xs) [(last (args xs)) p (= "Bool.true" (head-name r))]))))))

(defn replace-in
  "t with o replaced by x, outside any binder."
  [t o x]
  (cond (= t o) x
        (e/app? t) (e/app (replace-in (e/app-fn t) o x) (replace-in (e/app-arg t) o x))
        :else t))

(defn- def-reduce-opt [h as]
  (case h
    "Option.bind" (when (= 4 (count as))
                    (let [[_ β m f] as]
                      (case (head-name m)
                        "Option.some" (beta (e/app f (last (args m))))
                        "Option.none" (e/app (const "Option.none" [lvl/zero]) β)
                        nil)))
    "Option.getD" (when (= 3 (count as))
                    (let [[_ o d] as]
                      (case (head-name o) "Option.some" (last (args o)) "Option.none" d nil)))
    nil))

(defn- def-reduce-bool [h as]
  (case h
    "Bool.rec" (when (= 4 (count as))
                 (let [[_ a b c] as]
                   (case (head-name c) "Bool.false" a "Bool.true" b nil)))
    "Bool.and" (when (= 2 (count as))
                 (let [[a b] as]
                   (case (head-name a) "Bool.true" b "Bool.false" bfalse nil)))
    "Bool.or" (when (= 2 (count as))
                (let [[a b] as]
                  (case (head-name a) "Bool.true" btrue "Bool.false" b nil)))
    "Bool.not" (when (= 1 (count as))
                 (case (head-name (first as)) "Bool.true" bfalse "Bool.false" btrue nil))
    nil))

(defn- def-reduce-head
  "One definitional reduction at the head of x, or nil."
  [x]
  (let [h (head-name x)
        as (args x)]
    (or (def-reduce-opt h as)
        (def-reduce-bool h as)
        (case h
          "Int.toNat" (when (and (= 1 (count as)) (= "Int.ofNat" (head-name (first as)))) (first (args (first as))))
          "CljM.truthy" (when (= 1 (count as))
                          (let [v (first as)]
                            (case (head-name v) "CljM.V.vbool" (first (args v)) "CljM.V.vnil" bfalse nil)))
          nil))))

(defn def-reduce
  "x reduced outside any binder by definitional steps (beta, Int.toNat (Int.ofNat k),
   Option.bind/getD on constructors, CljM.truthy on vbool/vnil, Bool ops on literals)."
  [x]
  (let [x (beta x)
        x (if (e/app? x)
            (let [f (def-reduce (e/app-fn x)) a (def-reduce (e/app-arg x))]
              (if (and (identical? f (e/app-fn x)) (identical? a (e/app-arg x))) x (beta (e/app f a))))
            x)]
    (if-let [x' (def-reduce-head x)] (recur x') x)))

(defn find-any-cond
  "The outermost `if` on a Bool (`Bool.rec` with a constant motive) in t, outside any binder,
   or nil."
  [t]
  (cond (and (= "Bool.rec" (head-name t)) (= 4 (count (args t)))
             (not (e/has-loose-bvars? t))
             (not (e/has-loose-bvars? (e/lam-body (first (args t))))))
        t
        (e/app? t) (or (find-any-cond (e/app-fn t)) (find-any-cond (e/app-arg t)))
        :else nil))

(defn find-any-ite
  "The outermost `ite` (if on a Prop) in t, outside any binder, or nil."
  [t]
  (cond (and (= "ite" (head-name t)) (= 5 (count (args t))) (not (e/has-loose-bvars? t))) t
        (e/app? t) (or (find-any-ite (e/app-fn t)) (find-any-ite (e/app-arg t)))
        :else nil))

(defn decide-atom
  "A closed `Decidable.decide` inside a Bool connective c (outside any binder), or nil."
  [c]
  (case (head-name c)
    "Decidable.decide" (when-not (e/has-loose-bvars? c) c)
    ("Bool.and" "Bool.or") (let [[x y] (args c)] (or (decide-atom x) (decide-atom y)))
    "Bool.not" (decide-atom (first (args c)))
    nil))

(defn nat-eq-decide?
  "Is c `Decidable.decide (@Eq Nat a b) _`?"
  [c]
  (and (= "Decidable.decide" (head-name c))
       (let [p (first (args c))]
         (and (= "Eq" (head-name p)) (= nat (first (args p)))))))

(defn fvar-ids
  "The set of free-variable ids occurring in x (DAG-walked once per node)."
  [x]
  (let [seen (java.util.IdentityHashMap.)
        acc (volatile! (transient #{}))]
    (letfn [(go [e]
              (when (and (e/has-fvar-flag e) (not (.containsKey seen e)))
                (.put seen e true)
                (case (e/tag e)
                  :fvar (vswap! acc conj! (e/fvar-id e))
                  :app (do (go (e/app-fn e)) (go (e/app-arg e)))
                  :lam (do (go (e/lam-type e)) (go (e/lam-body e)))
                  :forall (do (go (e/forall-type e)) (go (e/forall-body e)))
                  :let (do (go (e/let-type e)) (go (e/let-value e)) (go (e/let-body e)))
                  :mdata (go (e/mdata-expr e))
                  :proj (go (e/proj-struct e))
                  nil)))]
      (go x)
      (persistent! @acc))))
