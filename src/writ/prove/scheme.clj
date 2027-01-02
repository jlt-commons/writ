(ns writ.prove.scheme
  "What a proof is made of, shared by the prover's search and the proof
  checker: a law as goals under hypotheses, the cases of an inductive type
  and the induction hypotheses at its smaller values, hypotheses taken
  apart into facts, and earlier laws as rewrite rules.  The search decides
  which of these to use; writ.prove.check replays its choices with these
  same definitions and the rewriter, and nothing else."
  (:require [clojure.string :as str]
            [writ.prove.term :as t :refer [head]]
            [writ.prove.rewrite :as rw]
            [writ.prove.returns :as returns]
            [writ.prove.returns.check :as check]
            [writ.prove.translate :as tr]))

;; --- goals -----------------------------------------------------------------------

(defn op? [p s] (and (seq? p) (symbol? (first p)) (= s (name (first p)))))

(defn split-foralls [p]
  (loop [p p, bs []]
    (if (op? p "forall")
      (let [[_ [x ty] body] p] (recur body (conj bs [x ty])))
      [bs p])))

(defn- literal-items
  "The items of collection form c when it is a literal of scalars: a
  vector, or a quoted vector or set; else nil."
  [c]
  (let [v (if (op? c "quote") (second c) c)]
    (when (and (or (vector? v) (and (set? v) (op? c "quote")))
               (every? #(or (nil? %) (boolean? %) (integer? %) (keyword? %) (string? %)) v))
      (vec v))))

(defn- every-items
  "[x body items] of (every? (fn [x] body) c), c a literal collection;
  else nil."
  [p]
  (when (and (op? p "every?") (= 3 (count p)))
    (let [[_ f c] p]
      (when (and (seq? f) (contains? #{"fn" "fn*"} (name (first f))) (= 3 (count f))
                 (vector? (second f)) (= 1 (count (second f))) (symbol? (first (second f))))
        (when-let [xs (literal-items c)]
          [(first (second f)) (nth f 2) xs])))))

(defn- bind-item
  "body with x bound to literal e: the binding taken inside an every? over a
  literal and an `and`, so that they come apart too."
  [x e body]
  (if-let [[y inner xs] (every-items body)]
    (if (= x y) body (list 'clojure.core/every? (list 'fn [y] (bind-item x e inner)) (list 'quote xs)))
    (if (op? body "and")
      (cons 'and (map #(bind-item x e %) (rest body)))
      (list 'clojure.core/let [x (list 'quote e)] body))))

(defn- range-of
  "[bindings hi] of a collection form that is (range hi), (range 0 hi) or (range k hi), k an
  integer literal, maybe the body of a fn literal applied to arguments, ((fn [s _] (range
  ..)) in {}), its parameters bound to them; [bindings k hi].  Else nil.  Every element of
  such a range is an integer from k up to below hi, and each such integer is one."
  [c]
  (let [r? (fn [f] (and (op? f "range") (<= 2 (count f) 3)
                        (or (= 2 (count f)) (integer? (second f)))))
        parts (fn [binds f] (if (= 2 (count f)) [binds 0 (second f)] [binds (second f) (nth f 2)]))]
    (cond
      (r? c) (parts [] c)
      (and (seq? c) (seq? (first c)) (contains? #{"fn" "fn*"} (name (ffirst c)))
           (= 3 (count (first c))) (vector? (second (first c)))
           (every? symbol? (second (first c))) (= (count (second (first c))) (count (rest c)))
           (r? (nth (first c) 2)))
      (parts (vec (interleave (second (first c)) (rest c))) (nth (first c) 2)))))

(defn- range-every
  "[x body binds lo hi] of (every? (fn [x] body) c), c a range-of form; else nil."
  [p]
  (when (and (op? p "every?") (= 3 (count p)))
    (let [[_ f c] p]
      (when (and (seq? f) (contains? #{"fn" "fn*"} (name (first f))) (= 3 (count f))
                 (vector? (second f)) (= 1 (count (second f))) (symbol? (first (second f))))
        (when-let [[binds lo hi] (range-of c)]
          [(first (second f)) (nth f 2) binds lo hi])))))

(defn- free-in? [x form] (boolean (some #{x} (tree-seq coll? seq form))))

(defn intro-ranges
  "Law p with each every? over an integer range in its goal, after its foralls and `=>`s,
  taken as a forall over an Int with the range's bounds as a hypothesis:

    (=> h (every? (fn [x] b) (range lo hi)))  as  (forall [x Int] (=> h (=> (<= lo x hi-1) b)))

  universal introduction, the forall moved out past h and past a let (x is renamed apart
  from every name of the law).  Each element of the range is such an Int, and each such Int an element."
  [law]
  (letfn [(fresh [x]
            (first (remove #(free-in? % law) (map #(symbol (str x "_" %)) (range)))))
          (intro [p]
            (cond
              (op? p "forall") (let [[_ b body] p
                                     [bs g] (intro body)]
                                 [(into [b] bs) g])
              (op? p "=>") (let [[bs g] (intro (nth p 2))]
                             [bs (list '=> (nth p 1) g)])
              ;; out past a let too: the forall's variable is fresh, so no binding
              ;; of the let names it
              (and (op? p "let") (= 3 (count p)) (vector? (second p)))
              (let [[bs g] (intro (nth p 2))
                    ;; the let over each side of an `=>`, which the goal takes apart
                    under (fn under [g] (if (op? g "=>")
                                          (list '=> (list (first p) (second p) (nth g 1)) (under (nth g 2)))
                                          (list (first p) (second p) g)))]
                [bs (under g)])
              (range-every p)
              (let [[x body binds lo hi] (range-every p)
                    y (fresh x)
                    body (list 'clojure.core/let [x y] body)
                    in (list 'clojure.core/let binds (list 'clojure.core/and (list 'clojure.core/<= lo y)
                                                           (list 'clojure.core/< y hi)))
                    [bs g] (intro body)]
                [(into [[y 'Int]] bs) (list '=> in g)])
              :else [[] p]))]
    (let [[bs g] (intro law)]
      (reduce (fn [acc b] (list 'forall b acc)) g (reverse bs)))))

(defn goal
  "{:hyps [term] :goals [term]} for a law body: `=>` adds its hypothesis,
  `and` asks for each part, an every? over a literal collection for each
  item, anything else is a term that must be truthy."
  [tctx vars p]
  (let [tm #(tr/lower-term tctx vars %)]
    (cond
      (op? p "=>") (let [{:keys [hyps goals]} (goal tctx vars (nth p 2))]
                     {:hyps (into [(tm (nth p 1))] hyps) :goals goals})
      (op? p "and") (let [gs (map #(goal tctx vars %) (rest p))]
                      (when (some (comp seq :hyps) gs) (tr/outside! "an `=>` inside `and`"))
                      {:hyps [] :goals (vec (mapcat :goals gs))})
      ;; true of each item: the body at each, a goal apart
      (every-items p) (let [[x body xs] (every-items p)]
                        (if (empty? xs)
                          {:hyps [] :goals [(tm true)]}
                          (goal tctx vars (cons 'and (map #(bind-item x % body) xs)))))
      (or (op? p "forall") (op? p "exists")) (tr/outside! (str "a nested `" (first p) "`"))
      :else {:hyps [] :goals [(tm p)]})))

;; --- cases of an inductive type ------------------------------------------------------

(defn plain [ty] (cond (symbol? ty) (symbol (name ty))
                        (seq? ty) (apply list (map plain ty))
                        (map? ty) (update-vals ty plain)
                        :else ty))

(defn taken-vars
  "The variables already in scope in opts and goal g (and hyps, when given)."
  ([opts g]
   (into (set (keys (:types opts))) (mapcat t/vars (concat (:hyps g) (:goals g)))))
  ([opts g hyps]
   (into (set (keys (:types opts))) (mapcat t/vars (cons g hyps)))))

(defn- fresh-name
  "Deterministic capture-avoiding symbol from base: base unchanged when not in
  used, else the first base-1, base-2, ... not in used."
  [used base]
  (if-not (contains? used base)
    base
    (first (remove used (map #(symbol (str base "-" %)) (iterate inc 1))))))

(defn- alloc-names
  "Allocate deterministic fresh symbols for bases in order, avoiding taken and
  earlier allocated names."
  [taken bases]
  (first (reduce (fn [[out used] base]
                   (let [s (fresh-name used base)]
                     [(conj out s) (conj used s)]))
                 [[] (or taken #{})]
                 bases)))

(defn- seq-cases
  "The cases of v of type (List el) or (Vec el): empty (and nil for a List),
  or a head and a tail."
  [v ty alloc]
  (let [el (second ty) [h tl] (alloc ["h" "t"])]
    (cond-> []
      (= 'List (first ty)) (conj {:desc (str v " = nil") :value t/tnil :types {} :smaller []})
      true (conj {:desc (str v " = ()") :value [:sq t/enil] :types {} :smaller []})
      true (conj {:desc (str v " = (" h " & " tl ")")
                  :value [:sq [:econs h tl]]
                  :types {h el tl {:writ/elems el}}
                  :smaller (cond-> [[:sq tl] [:sq t/enil]]
                             (= 'List (first ty)) (conj t/tnil))}))))

(defn- nat-cases [v alloc]
  (let [[p] (alloc ["p"])]
    [{:desc (str v " = 0") :value [:lit 0] :types {} :smaller []}
     {:desc (str v " = " p " + 1") :value [:lin 1 [[p 1]]] :types {p 'Nat} :smaller [p]}]))

(defn- data-type?
  "Is ty a data type tenv declares (not a type variable)?"
  [ty tenv]
  (let [h (if (seq? ty) (first ty) ty)]
    (and (symbol? h) (get tenv h) (not (:tvar (get tenv h))))))

(defn- ctor-cases
  "One case per constructor of the data type ty, its fields as fresh
  variables, those of type ty itself smaller."
  [v ty tenv alloc]
  (let [[h args] (if (seq? ty) [(first ty) (vec (rest ty))] [ty []])
        d (get tenv h)
        sub (zipmap (:params d) args)
        subst-ty (fn st [x] (cond (symbol? x) (get sub x x)
                                  (seq? x) (apply list (map st x))
                                  :else x))]
    (vec (for [[c info] (sort-by (comp str key) (:ctors d))
               :let [fs (mapv subst-ty (:fields info))
                     vs (alloc (mapv #(str (str/lower-case (str c)) (inc %)) (range (count fs))))]]
           {:desc (str v " = [:" c (apply str (map #(str " " %) vs)) "]")
            :value [:sq (t/elems-of (into [[:lit (keyword (str c))]] vs))]
            :types (zipmap vs fs)
            :smaller (vec (for [[x f] (map vector vs fs) :when (= (plain f) ty)] x))}))))

(defn cases
  "The cases of variable v of type ty: [{:desc :value :types {var type}
  :smaller [term]}], or nil when ty is not inductive.  When taken is given,
  fresh variable names avoid every symbol in it."
  ([v ty tenv] (cases v ty tenv nil))
  ([v ty tenv taken]
   (let [ty (plain ty)
         alloc (fn [suffixes] (alloc-names taken (mapv #(symbol (str v "-" %)) suffixes)))]
     (cond
       (and (seq? ty) (contains? '#{List Vec} (first ty))) (seq-cases v ty alloc)
       (= 'Nat ty) (nat-cases v alloc)
       (data-type? ty tenv) (ctor-cases v ty tenv alloc)
       :else nil))))

(defn int-bound?
  "Is e an integer term an induction can climb to: an integer in every
  part, so e - v is an integer that falls by one at each step."
  [ctx e]
  (if (= :lin (head e))
    (every? #(rw/int-term? ctx (first %)) (nth e 2))
    (rw/int-term? ctx e)))

(defn climbing-cases
  "The cases of an induction on integer variable v climbing to bound e,
  the scheme of a loop whose index counts up to a limit: v at or past e,
  with no hypothesis, and v below e, with the law at v + 1.  The measure
  is e - v: the second case holds only while it is positive, and it falls
  by one at each step, so every v is reached from a first case in finitely
  many.  e must not mention v, and must be an integer."
  [v e]
  (let [shown (pr-str (t/show e))]
    [{:desc (str shown " <= " v) :value v :hyp [:call '<= e v] :types {} :smaller []}
     {:desc (str v " < " shown) :value v :hyp [:call '< v e] :types {} :smaller [[:call 'inc v]]}]))

;; --- recognizers ------------------------------------------------------------------
;; A law proved for every value of a type holds at a term only if the term
;; is of that type.  The prover's logic is untyped, like ACL2's: a type is
;; a hypothesis, and a recognizer states it.  Each recognizer takes a value
;; apart the way the type's cases do, so what it accepts is what a proof
;; over the type covers.

(def ^:private scalar-checks
  '{Bool boolean? String string? Char char? Keyword keyword? Symbol symbol?
    Float number? Double number?})

(def ^:private rec-var '%x)

(defn- type-var? [tenv ty]
  (or (= 'Any ty)
      (and (symbol? ty) (:tvar (get tenv ty)))
      (and (symbol? ty) (not (get tenv ty)) (not (contains? scalar-checks ty))
           (not (contains? '#{Nat Int Unit} ty)))))

(defn- rec-name [ty]
  (symbol "writ.prove.types"
          (str (-> (pr-str ty) (str/replace #"[\s()]+" "-") (str/replace #"^-|-$" "")) "?")))

(defn- conj-terms [cs]
  (if (empty? cs)
    [:lit true]
    (reduce (fn [a c] [:if c a [:lit false]]) (reverse cs))))

(defn recognizers
  "Recognizers for `types` (and the types their parts have) under tenv:
  {:names {type name} :defs {name def} :checks {type template} :lists
  #{name}}.  A template is a term in `%x` saying a value is of the type:
  :any for a type every value is of (a type variable), and no entry for a
  type with no recognizer (a set, a map, a fn), which only a variable of
  that type is known to be."
  [tenv types]
  (let [out (atom {:names {} :defs {} :checks {} :lists #{}})
        bad (atom #{})]
    (letfn [(check [ty e]
              (let [ty (plain ty)]
                (cond
                  (= 'Nat ty) [:if [:call 'integer? e] [:call '<= [:lit 0] e] [:lit false]]
                  (= 'Int ty) [:call 'integer? e]
                  (= 'Unit ty) [:call '= e t/tnil]
                  (contains? scalar-checks ty) [:call (scalar-checks ty) e]
                  (type-var? tenv ty) [:lit true]
                  (and (seq? ty) (= 'Vec (first ty)))
                  (when-let [n (rec ty)] [:if [:call 'vector? e] [:app n e] [:lit false]])
                  :else (when-let [n (rec ty)] [:app n e]))))
            (rec [ty]
              (let [known (:names @out)]
                (if (contains? known ty)
                  (get known ty)
                  (let [n (rec-name ty)
                        _ (swap! out assoc-in [:names ty] n)
                        body (body-of ty rec-var)]
                    (if body
                      (do (swap! out assoc-in [:defs n]
                                 {:params [rec-var] :body body
                                  ;; each call is of a part of the value: its rest
                                  ;; or first where it has one, a field by its tag
                                  :ends '[Any]
                                  :recursive? (boolean (some #(and (= :app (head %)) (= n (second %)))
                                                             (t/subterms body)))})
                          n)
                      (do (swap! bad conj n) n))))))
            (body-of [ty x]
              (let [[h & args] (if (seq? ty) ty [ty])]
                (cond
                  (contains? '#{List Vec} h)
                  (when-let [c (check (first args) [:call 'first x])]
                    (swap! out update :lists conj (rec-name ty))
                    [:if [:call 'seq x]
                     [:if c [:app (rec-name ty) [:call 'rest x]] [:lit false]]
                     (if (= 'List h)
                       [:if [:call '= x t/tnil] [:lit true] [:call '= x [:sq t/enil]]]
                       [:call '= x [:sq t/enil]])])

                  (= 'Tuple h)
                  (let [cs (map-indexed (fn [i a] (check a [:call 'nth x [:lit i]])) args)]
                    (when (every? some? cs)
                      [:if [:call '= [:call 'count x] [:lit (count args)]] (conj-terms cs) [:lit false]]))

                  (and (symbol? h) (get tenv h) (:ctors (get tenv h)))
                  (let [d (get tenv h)
                        sub (zipmap (:params d) args)
                        st (fn st [y] (cond (symbol? y) (get sub y y) (seq? y) (apply list (map st y)) :else y))
                        arms (for [[c info] (sort-by (comp str key) (:ctors d))
                                   :let [fs (map st (:fields info))
                                         cs (map-indexed (fn [i f] (check f [:call 'nth x [:lit (inc i)]])) fs)]]
                               (when (every? some? cs)
                                 [[:call '= [:call 'first x] [:lit (keyword (str c))]]
                                  [:if [:call '= [:call 'count x] [:lit (inc (count fs))]] (conj-terms cs) [:lit false]]]))]
                    (when (every? some? arms)
                      (reduce (fn [e [c b]] [:if c b e]) [:lit false] (reverse arms))))

                  :else nil)))]
      (doseq [ty types] (check ty rec-var))
      ;; a recognizer whose type, or a part's, has none is dropped, and so
      ;; is every one that calls it
      (loop []
        (let [{:keys [defs]} @out
              gone (set (for [[n d] defs
                              :when (or (contains? @bad n)
                                        (some #(and (= :app (head %)) (contains? @bad (second %))
                                                    (not= n (second %)))
                                              (t/subterms (:body d))))]
                          n))]
          (when (seq gone)
            (swap! bad into gone)
            (swap! out update :defs #(apply dissoc % gone))
            (recur))))
      (let [{:keys [names] :as o} @out
            all (into (set types) (keys names))]
        (assoc o
               :names (into {} (remove (fn [[_ n]] (contains? @bad n))) names)
               :lists (set (remove #(contains? @bad %) (:lists o)))
               :checks (into {} (for [ty all
                                      :let [ty (plain ty)
                                            c (cond (type-var? tenv ty) :any
                                                    (contains? '#{Nat Int} ty) nil
                                                    :else (let [c (check ty rec-var)]
                                                            (when-not (some #(and (= :app (head %)) (contains? @bad (second %)))
                                                                            (t/subterms c))
                                                              c)))]
                                      :when c]
                                  [ty c])))))))

;; --- goals under hypotheses ---------------------------------------------------

(defn truthy? [x]
  (case (head x) :lit (not (false? (second x))) (:sq :fn :cfn) true false))

(defn falsy? [x] (or (= t/tnil x) (= [:lit false] x)))

(defn solve-eq
  "For d = 0, a variable and the term it equals, when some variable has
  coefficient 1 or -1 in d."
  [d]
  (let [[c pairs] (cond (= :lin (head d)) [(second d) (nth d 2)]
                        (symbol? d) [0 [[d 1]]]
                        :else [nil nil])]
    (when c
      (first (for [[x k] pairs
                   :let [others (remove #(= x (first %)) pairs)]
                   ;; x must not occur in the rest, or putting it in solves nothing
                   :when (and (symbol? x) (contains? #{1 -1} k)
                              (not-any? #(contains? (t/vars (first %)) x) others))
                   ;; x*k + c + others = 0  =>  x = -(c + others)/k
                   :let [m {:c (- (* k c)) :m (into {} (map (fn [[a j]] [a (- (* k j))])) others)}]]
               [x (rw/lin->term m)])))))

(defn assume-hyp
  "[ctx vacuous?] with hypothesis h, already normalised, taken as true.
  (if c a false) holds when c and a do, as does (if c a c), the shape
  `and` lowers to; (if c false b) holds when c does not and b does.  So
  each part becomes a fact of its own."
  [ctx h]
  (cond
    (truthy? h) [ctx false]
    (falsy? h) [ctx true]
    (and (= :if (head h)) (or (falsy? (nth h 3)) (= (nth h 1) (nth h 3))))
    (let [[c1 v1] (assume-hyp ctx (nth h 1))]
      (if v1 [c1 true] (assume-hyp c1 (rw/normalize c1 (nth h 2)))))
    ;; a hypothesis that holds did not throw, so it took the branch that
    ;; does not: (if c a (throw)) holds when c and a do
    (and (= :if (head h)) (= [:bottom] (nth h 3)))
    (let [[c1 v1] (assume-hyp ctx (nth h 1))]
      (if v1 [c1 true] (assume-hyp c1 (rw/normalize c1 (nth h 2)))))
    (and (= :if (head h)) (= [:bottom] (nth h 2)))
    (let [c1 (rw/assume ctx (nth h 1) false)]
      (assume-hyp c1 (rw/normalize c1 (nth h 3))))
    (= [:bottom] h) [ctx true]
    (and (= :if (head h)) (falsy? (nth h 2)))
    (let [c1 (rw/assume ctx (nth h 1) false)]
      (assume-hyp c1 (rw/normalize c1 (nth h 3))))
    :else [(rw/assume ctx h true) false]))

(defn subst-all
  "opts, g and hyps with the variable substitution m applied throughout,
  the induction hypotheses included."
  [opts g hyps m]
  (let [s #(t/subst % m)]
    [(-> opts
         (update :unran #(into #{} (map s) %))
         (update :ih (fn [ih] (mapv (fn [i] (-> i (update :lhs s) (update :rhs s) (update :law s)
                                                (update :hyp #(some-> % s))))
                                    ih))))
     (s g) (mapv s hyps)]))

(defn split-equation
  "The [x v] that the case where condition c holds puts in, v for x, or
  nil when it is taken as a fact instead.  In a guarded case (see
  induction-case) v holds no call: one from a branch the goal did not
  take would then stand where the goal reads x, as if it had run."
  [opts c]
  (when (= :ieq (head c))
    (when-let [[_ v :as xv] (solve-eq (second c))]
      (when-not (and (or (:guarded opts) (contains? (:unran opts) c))
                     (some #(contains? #{:call :app :ap} (head %)) (t/subterms v)))
        xv))))

(defn instance [g-terms v value]
  (mapv #(t/subst % {v value}) g-terms))

;; a value by its form: no variable in it, and no call
(defn- closed-value? [t]
  (or (t/lit? t) (= t/tnil t)
      (and (vector? t) (empty? (t/vars t))
           (not-any? #(contains? #{:app :call :ap} (head %)) (t/subterms t)))))

(defn- ih-rule
  "The rewrite {:lhs :rhs} that goal g, taken as true, is under ctx, where
  n normalises."
  [ctx n g]
  (if (and (= :call (head g)) (= '= (second g)) (= 4 (count g)))
    (let [[a b] (rw/equal-sides ctx (n (nth g 2)) (n (nth g 3)))]
      ;; (= :Miss (f x)) rewrites (f x) to :Miss, not the other way, and
      ;; (= id (f x)) rewrites (f x) to id: a bare variable on the left
      ;; would match every term
      (if (and (or (closed-value? a) (symbol? a)) (not (closed-value? b)) (not (symbol? b)))
        {:lhs b :rhs a}
        {:lhs a :rhs b}))
    {:lhs (n g) :rhs [:lit true]}))

(defn ih-for
  "The law at a smaller value, as rewrites: an equality rewrites its left
  side to its right, anything else rewrites to true.  :law is the law
  there as it stands, for whether it returned."
  [opts {:keys [hyps goals]} v smaller]
  (let [free (:ih-free opts)
        ;; a variable the law is quantified over as well stays free in the
        ;; hypothesis: renamed to a pattern variable, and held to its type
        ren (into {} (map (fn [[x _]] [x (symbol (str "?ih%" x))])) free)
        pvars (set (vals ren))
        nctx (rw/context (-> opts (dissoc :ih)
                             (update :types merge (into {} (map (fn [[x ty]] [(ren x) ty])) free))))
        n #(rw/normalize (rw/hold-calls! nctx %) %)
        type-hyps (for [[x ty] free
                        :when (contains? '#{Nat Int} ty)]
                    (cond-> [:call 'integer? (ren x)]
                      (= 'Nat ty) (as-> h [:if h [:call '<= [:lit 0] (ren x)] [:lit false]])))
        hyp (when (seq (concat hyps type-hyps))
              (reduce (fn [a b] [:if a b [:lit false]])
                      (concat (map #(t/subst % ren) hyps) type-hyps)))]
    (vec (for [s smaller
               g goals
               :let [gi (t/subst (t/subst g ren) {v s})
                     hi (some-> hyp (t/subst {v s}))]]
           (cond-> (assoc (ih-rule nctx n gi) :hyp hi :law (if hi [:if hi gi [:lit true]] gi))
             (seq pvars) (assoc :vars pvars
                                :types (into {} (map (fn [[x ty]] [(ren x) (plain ty)])) free)))))))

(defn useful-ih
  "The hypotheses that can rewrite something: not one whose left side
  normalised to a bare variable, which would match every term."
  [ihs]
  (vec (remove (comp symbol? :lhs) ihs)))

(defn replace-term [t from to]
  (cond (= t from) to
        (and (vector? t) (not (contains? #{:lit :cfn} (head t))))
        (if (= :lin (head t))
          [:lin (second t) (mapv (fn [[a k]] [(replace-term a from to) k]) (nth t 2))]
          (into [(head t)] (map #(replace-term % from to)) (rest t)))
        :else t))

(defn lemma-rules
  "An earlier proved law as rewrite rules: each equality rewrites its left
  side to its right, anything else rewrites to true, under the law's
  hypotheses.  Its variables are renamed apart and become pattern
  variables; its sides are normalised the way a goal's subterms are."
  ([lemma defs tenv own] (lemma-rules lemma defs tenv own {}))
  ([{:keys [name prop]} defs tenv own extra]
  (try
    (let [[bs body] (split-foralls prop)
          ren (into {} (map (fn [[x _]] [x (symbol (str "?" name "%" x))])) bs)
          vars (mapv first bs)
          g (goal (tr/context own) vars body)
          types (into {} (map (fn [[x ty]] [(ren x) (plain ty)])) bs)
          ctx (rw/context (merge extra {:defs defs :tenv tenv :types types}))
          n #(rw/normalize ctx (t/subst % ren))
          law-of (fn [gl] (t/subst (reduce (fn [a b] [:if b a [:lit true]]) gl (reverse (:hyps g))) ren))
          hyp (when (seq (:hyps g))
                (t/subst (reduce (fn [a b] [:if a b [:lit false]]) (:hyps g)) ren))]
      (when (seq bs)
        (vec (for [gl (:goals g)
                   :let [calls (fn [x] (count (filter #(= :app (head %)) (t/subterms x))))
                         [l r] (if (and (= :call (head gl)) (= '= (second gl)) (= 4 (count gl)))
                                 (let [a (n (nth gl 2)) b (n (nth gl 3))]
                                   ;; rewrite toward fewer calls of definitions:
                                   ;; (= (+ a b) (total ...)) rewrites the call
                                   (if (< (calls a) (calls b)) [b a] [a b]))
                                 [(n gl) [:lit true]])]
                   :when (not (or (symbol? l) (= :lin (head l))))
                   :let [law (law-of gl)]
                   rule (cons {:name name :vars (set (vals ren)) :types types :hyp hyp :lhs l :rhs r :law law}
                              ;; (not P) says P is false where P is a boolean: a test
                              ;; on P meets P, not its negation
                              (when (and (= [:lit true] r) (= :call (head l)) (= 'not (second l))
                                         (= 3 (count l)) (not (symbol? (nth l 2))))
                                [{:name name :vars (set (vals ren)) :types types :hyp hyp
                                  :lhs (nth l 2) :rhs [:lit false] :bool-only true :law law}]))]
               rule))))
    (catch clojure.lang.ExceptionInfo _ nil))))


;; --- the steps a proof takes ------------------------------------------------------

(defn- take-unran
  "assume-hyp of h, a split's test that nothing ran: its facts are noted,
  for they do not say that the calls in them returned."
  [ctx h]
  (let [[c vacuous] (assume-hyp ctx h)]
    [(update c :unran-facts (fnil into #{}) (remove (set (keys (:facts ctx)))) (keys (:facts c)))
     vacuous]))

(defn- take-all
  "[ctx vacuous?] with each of hs, normalised in turn, taken as true."
  [ctx0 hs]
  (reduce (fn [[c vac] h]
            (cond vac [c vac]
                  (contains? (:unran ctx0) h) (take-unran c (rw/normalize c h))
                  :else (assume-hyp c (rw/normalize c h))))
          [ctx0 false] hs))

(defn reads-what-returned?
  "Does a goal under opts read only some of its induction hypotheses,
  those that returned if it did?"
  [opts]
  (boolean (and (:guarded opts) (seq (:ih opts)))))

(defn- those-that-returned
  "Of induction hypotheses ihs, those that return wherever goal g and its
  ran facts do: the law may throw at the smaller value, where it says
  nothing.  Read without the lemmas, whose right sides g may not have
  run, and with the hypotheses' calls held folded, for g to hold them as
  they are."
  [ctx ihs g]
  (let [ctx (reduce rw/hold-calls! (check/contracts-only ctx) (mapcat (juxt :law :lhs) ihs))
        facts (remove (or (:unran-facts ctx) #{}) (keys (:facts ctx)))
        calls (into (returns/ran (rw/normalize ctx g))
                    (mapcat #(returns/ran (rw/normalize ctx %)))
                    facts)]
    (filterv (fn [{:keys [vars law]}] (and (empty? vars) (check/goal-returns? ctx calls law))) ihs)))

(defn- under-ih
  "[ctx vacuous? n]: ctx, its hypotheses taken, with the induction
  hypotheses ihs read under them, and the goal term g normalised there.
  One that returned where g does is a fact; another is a rule, which
  answers for itself wherever it is used, but in a guarded case is not
  read at all."
  [opts ctx vacuous ihs g]
  (let [returned (if vacuous #{} (set (those-that-returned ctx ihs g)))
        ihs (cond->> (mapv #(assoc % :returned (contains? returned %)) ihs)
              (and (reads-what-returned? opts) (not vacuous)) (filterv :returned))
        ctx (assoc ctx :ih (mapv (fn [i] (update i :lhs #(rw/normalize (rw/hold-calls! ctx %) %))) ihs))
        ;; an unconditional hypothesis that is a linear comparison is a
        ;; fact too: the arithmetic reads facts, and a rewrite of the
        ;; comparison itself never meets 0 <= h + (f t) with 0 <= (f t)
        ctx (reduce (fn [c {:keys [hyp lhs rhs vars returned]}]
                      (if (and returned (nil? hyp) (empty? vars) (= [:lit true] rhs)
                               (contains? #{:le :ieq} (t/head lhs)))
                        (rw/assume c lhs true)
                        c))
                    ctx (:ih ctx))
        ;; a boolean hypothesis whose own hypothesis holds here is a fact,
        ;; each of its parts: (<= (inc i) x) then gives (<= i x), where a
        ;; rewrite would need the goal's term to be the hypothesis's
        [ctx vacuous] (reduce (fn [[c vac] {:keys [hyp lhs rhs vars returned]}]
                                (if (and returned (not vac) (= [:lit true] rhs) (empty? vars)
                                         (or (nil? hyp) (true? (rw/truthiness c (rw/normalize c hyp)))))
                                  ;; read again under the facts so far: a hypothesis
                                  ;; that x is an integer lets (<= 0 x) be arithmetic
                                  ;; -- but not by the hypotheses, which would read it
                                  ;; as true
                                  (assume-hyp c (rw/normalize (assoc c :ih [] :memo (atom {})) lhs))
                                  [c vac]))
                              [ctx vacuous] (if vacuous [] (:ih ctx)))
        ctx (assoc ctx :memo (atom {}) :stuck (atom #{}) :int-memo (atom {}))]
    [ctx vacuous (when-not vacuous (rw/normalize ctx g))]))

(defn vacuous?
  "Is one of hyps false, read as case-context reads them, its goal left
  unread?"
  [opts hyps]
  (let [[ctx vacuous] (take-all (rw/context (dissoc opts :ih)) hyps)]
    (or vacuous (second (take-all ctx hyps)))))

(defn case-context
  "[ctx vacuous? n]: the hyps taken as facts, the induction hypotheses read
  under them, and the goal g normalised there.  vacuous? when a hypothesis
  is false, and then there is nothing to prove."
  [opts g hyps]
  (let [[ctx vacuous] (take-all (assoc (rw/context (dissoc opts :ih)) :unran (:unran opts)) hyps)
        ;; a hypothesis read before a later one decided its test (an or
        ;; whose first case a split ruled out) is read again under all of
        ;; them
        [ctx vacuous] (if vacuous [ctx vacuous] (take-all ctx hyps))]
    (under-ih opts ctx vacuous (:ih opts) g)))

(defn case-context-after
  "case-context for hyps, the last of them a split's new case, built on
  parent, the [ctx vacuous? n] case-context gave the hyps before it.  The
  parent's facts stand, and its goal and induction hypotheses are already
  normal under them: they are normalised again under the new fact, not
  from the start.  An equal term under fewer facts is equal under more,
  so this is the same goal; it is a search's shortcut, and the checker
  still reads each case from the start."
  [opts parent hyps]
  (let [[pctx _ n] parent
        base (assoc pctx :unran (:unran opts) :ih [] :memo (atom {}) :stuck (atom #{}) :int-memo (atom {})
                    :held (atom #{}) :used-ih (atom 0) :fuel (atom (or (:fuel opts) 20000)))
        [ctx vacuous] (take-all base [(peek hyps)])
        [ctx vacuous] (if vacuous [ctx vacuous] (take-all ctx hyps))]
    (under-ih opts ctx vacuous (:ih pctx) n)))

(defn element-opts
  "opts for the element-by-element goals of extensional at index i.  In a
  guarded case they get no hypotheses: = may stop before it has counted
  either side."
  [opts i]
  (cond-> (assoc-in opts [:types i] 'Nat)
    (:guarded opts) (assoc :ih [])))

(defn extensional
  "For a normal goal n that says two sequences are =, the goals that say
  it element by element at index variable i: {:count-goal :nth-hyp
  :nth-goal}.  Two values that are never nil and are sequences or vectors
  are = when they have the same count and, at each i below it, = elements.
  nil when n is not such an equality."
  [ctx n i]
  (when (and (= :call (t/head n)) (= '= (second n)) (= 4 (count n)))
    (let [[_ _ a b] n]
      (when (and (rw/seq-value? ctx a) (rw/seq-value? ctx b))
        {:count-goal [:call '= [:call 'count a] [:call 'count b]]
         :nth-hyp [:call '< i [:call 'count a]]
         :nth-goal [:call '= [:call 'nth a i] [:call 'nth b i]]}))))

(defn data-cases
  "One case per constructor of v's data type, as [[value types] ...]; nil
  when v is not of a data type.  A case split, not induction: no case
  gets a hypothesis."
  ([opts v] (data-cases opts v nil))
  ([opts v taken]
   (let [ty (get-in opts [:types v])
         h (if (seq? ty) (first ty) ty)
         d (when (symbol? h) (get-in opts [:tenv h]))]
     (when (and d (:ctors d) (not (:tvar d)))
       (mapv (juxt :value :types) (cases v ty (:tenv opts) taken))))))

(defn list-cases
  "The two shapes of an unknown list of elements v: empty, and a head and
  a tail, as [[value types] [value types]]."
  ([opts v] (list-cases opts v nil))
  ([opts v taken]
   (let [el (:writ/elems (get-in opts [:types v]))
         [h tl] (alloc-names taken [(symbol (str v "h")) (symbol (str v "t"))])]
     [[t/enil {}] [[:econs h tl] {h el tl {:writ/elems el}}]])))

(defn induction-case
  "[opts gi] for case c of induction on v: its variables typed, the law at
  the case's smaller values as hypotheses, the case's own condition
  (a climbing case's) as one more, and the goals at the case.  A
  hypothesis says the law is true at the smaller value, where a proof
  otherwise says true or throwing, so every case is to return as well
  (:total): (< (nth v 0) (nth v 0)) throws at [], and taken as true of
  the tail it is a false hypothesis.  Under :guarded a case that throws
  is done, and a goal reads only the hypotheses that returned if it did
  (under-ih)."
  [opts g v c]
  (let [opts* (-> opts (update :types merge (:types c)) (assoc :ih []))
        opts* (assoc opts* :ih (useful-ih (ih-for opts* g v (:smaller c))))
        opts* (if (:guarded opts) opts* (assoc opts* :total true))]
    [opts* {:hyps (cond-> (instance (:hyps g) v (:value c)) (:hyp c) (conj (:hyp c)))
            :goals (instance (:goals g) v (:value c))}]))

(defn- eq-goal? [g] (and (= :call (head g)) (= '= (second g)) (= 4 (count g))))

(defn generalization
  "The goal of generalising: equality hypothesis ih used right to left,
  then recursive call `call` replaced by fresh variable ys throughout.
  nil when ih is not an equality, or the call does not occur, or in a
  guarded case, whose hypotheses a goal must have run to use."
  [opts {:keys [hyps goals]} {:keys [lhs rhs hyp]} call ys]
  (when (and (nil? hyp) (not= [:lit true] rhs) (not (:guarded opts)))
    (let [ctx (rw/context (dissoc opts :ih))
          n* #(rw/normalize ctx %)
          ;; an equality keeps its shape, each side normalised, so the
          ;; induction on the new variable gets an equation to rewrite by
          n (fn [g] (if (eq-goal? g) [:call '= (n* (nth g 2)) (n* (nth g 3))] (n* g)))
          goals* (mapv #(replace-term (n %) rhs lhs) goals)]
      (when (some #(some #{call} (t/subterms %)) goals*)
        {:hyps (mapv #(replace-term (n %) call ys) hyps)
         :goals (mapv #(replace-term % call ys) goals*)}))))

(defn accumulator-goals
  "For a fold `call` from 0 and the same fold `c-acc` from integer acc:
  that it gives an integer, and that it is acc plus the fold from 0."
  [call c-acc acc]
  [{:hyps [] :goals [[:call 'integer? c-acc]]}
   {:hyps [] :goals [[:call '= c-acc [:call '+ acc call]]]}])

(defn accumulator-rule
  "A proved accumulator goal as a rewrite rule, its acc and law variables
  free, acc held to be an integer."
  [opts nm goal acc law-vars]
  (let [ren (into {} (map (fn [x] [x (symbol (str "?" nm "%" x))])) (cons acc law-vars))
        g (t/subst (first (:goals goal)) ren)
        ctx (rw/context (-> opts (dissoc :ih)
                            (update :types merge
                                    (into {} (map (fn [[x v]] [v (if (= x acc) 'Int (get-in opts [:types x]))]))
                                          ren))))
        n #(rw/normalize ctx %)
        hyp [:call 'integer? (ren acc)]
        types (into {} (keep (fn [[x v]] (when-let [ty (if (= x acc) 'Int (get-in opts [:types x]))]
                                           [v (plain ty)])))
                    ren)]
    (if (= 'integer? (second g))
      {:name nm :vars (set (vals ren)) :types types :hyp hyp :lhs (n g) :rhs [:lit true] :law g}
      {:name nm :vars (set (vals ren)) :types types :hyp hyp :lhs (n (nth g 2)) :rhs (n (nth g 3)) :law g})))

(defn cross-fertilize
  "Goal g with each induction hypothesis of opts that is an equation, and
  has no free variables, used right to left: its right side, wherever g
  holds it, put back as its left.  (evaluate a env) becomes (evaluate
  (simplify a) env), so both sides of the goal read (simplify a), and a
  split on its tag unfolds both alike.  Cross-fertilisation, as Boyer and
  Moore's waterfall has it: equals for equals.  Not in a guarded case,
  nor by a hypothesis that may have thrown where g, normalised under ctx,
  did not."
  [opts ctx g]
  (reduce (fn [g {:keys [lhs rhs vars hyp]}]
            (if (and (empty? vars) (nil? hyp) lhs (not= [:lit true] rhs) (not (symbol? rhs)))
              (replace-term g rhs lhs)
              g))
          g (when-not (:guarded opts) (those-that-returned ctx (:ih opts) g))))

(defn split-opts
  "opts for the cases of a split of g, under hyps, on test c.  One whose
  calls g did not run may throw, and then neither case's fact holds: it is
  noted (:unran), so that its facts are not read as having returned."
  [opts g hyps c]
  (if (check/goal-returns? (rw/context (dissoc opts :ih)) #{} c)
    opts
    (let [[ctx vacuous n] (case-context opts g hyps)]
      (if (or vacuous (every? (check/ran-in ctx [n]) (returns/ran c)))
        opts
        (update opts :unran (fnil conj #{}) c [:call 'not c])))))
