(ns writ.prove.rewrite.known
  "What the rewriter knows of a term under a context: its type, whether it
  is an integer, a natural or a boolean, whether a condition on it is
  decided, whether it is truthy, whether it can hold a NaN, and what an
  induction hypothesis or a proved lemma rewrites it to."
  (:require [writ.prove.rewrite.linear :refer [lin+ lin* lin->term lin-neg-canon infeasible?]]
            [writ.prove.rewrite.rules :refer [pvar?]]
            [writ.pattern :as p]
            [writ.kind :as kind]
            [writ.prove.term :as t :refer [head]]))

(def ^:private normalizer
  "writ.prove.rewrite/normalize, which reads what this namespace knows and
  so requires it: found when first called."
  (delay (resolve 'writ.prove.rewrite/normalize)))

(defn- normalize [ctx x] ((force normalizer) ctx x))

;; --- integers ------------------------------------------------------------------

(def ^:private int-types '#{Nat Int})

(declare proved-integer?)

(def ^:private int-list-types '#{(List Nat) (List Int) (Vec Nat) (Vec Int)})

(defn int-elems?
  "Is every element of this collection an integer, by the types?"
  [ctx c]
  (letfn [(elems-ok? [e]
            (cond
              (symbol? e) (contains? #{{:writ/elems 'Nat} {:writ/elems 'Int}} (get-in ctx [:types e]))
              :else (case (head e)
                      :enil true
                      :econs (and (or (t/int-lit? (nth e 1))
                                      (and (symbol? (nth e 1))
                                           (contains? int-types (get-in ctx [:types (nth e 1)]))))
                                  (elems-ok? (nth e 2)))
                      :eapp (and (elems-ok? (nth e 1)) (elems-ok? (nth e 2)))
                      :elems (int-elems? ctx (second e))
                      false)))]
    (cond
      (symbol? c) (contains? int-list-types (get-in ctx [:types c]))
      (= :nil (head c)) true
      (= :sq (head c)) (elems-ok? (second c))
      :else false)))

(declare int-term?)

(defn- division?
  "quot, mod or rem of an integer by a nonzero integer literal: an integer."
  [ctx t]
  (and (= :call (head t)) (contains? '#{quot mod rem} (second t)) (= 4 (count t))
       (t/int-lit? (nth t 3)) (not (zero? (second (nth t 3))))
       (int-term? ctx (nth t 2))))

(defn record-type?
  "Is ty a record, a map of keys to their types?"
  [ty]
  (and (map? ty) (seq ty) (not (contains? ty :writ/elems)) (every? keyword? (keys ty))))

(declare lemma-rewrite known-literal term-type)

(defn data-type-of-term
  "The data type term x is known to be a value of: ty, its own type, when
  that is one, or the type of a recognizer a fact or a proved contract
  says holds of it, (Expr? (simplify e)).  nil otherwise."
  [ctx x ty]
  (let [data? (fn [ty] (and (symbol? ty) (:ctors (get-in ctx [:tenv ty]))))]
    (or (when (data? ty) ty)
        (some (fn [[rty nm]]
                (when (and (data? rty)
                           (or (true? (get (:facts ctx) [:app nm x]))
                               (= [:lit true] (lemma-rewrite ctx [:app nm x]))))
                  rty))
              (get-in ctx [:recognizers :names])))))

(defn- tag-equality
  "(= (first s) kw) for s a data value: false when kw is none of its
  type's tags, true when the facts rule out every other, nil otherwise."
  [ctx a kw]
  (let [s (nth a 2)]
    (when-let [dty (data-type-of-term ctx s (term-type ctx s))]
      (let [tags (map #(keyword (str (key %))) (:ctors (get-in ctx [:tenv dty])))]
        (cond
          (not (some #{kw} tags)) [:lit false]
          (every? #(or (= % kw) (false? (get (:facts ctx) [:call '= a [:lit %]]))) tags) [:lit true]
          :else nil)))))

(defn- known-tag
  "The constructor tag of x, a value of data type dty: the one the facts
  say, or the one left when they rule out every other."
  [ctx x dty]
  (or (known-literal ctx [:call 'first x])
      (let [tags (map #(keyword (str (key %))) (:ctors (get-in ctx [:tenv dty])))
            left (remove #(false? (get (:facts ctx) [:call '= [:call 'first x] [:lit %]])) tags)]
        (when (= 1 (count left)) (first left)))))

(defn data-field-type
  "The type of field k (1 the first) of term x, a value of a data type
  whose constructor the facts fix: (nth s 1) where s is an Expr -- a
  variable of that type, a value its recognizer is a fact of, or a call a
  proved contract says makes one -- and (first s) is :num.  nil
  otherwise."
  [ctx x k ty]
  (when (and (integer? k) (pos? k))
    (let [dty (data-type-of-term ctx x ty)
          tag (when dty (known-tag ctx x dty))]
      (when (keyword? tag)
        (some (fn [[c info]]
                (when (= tag (keyword (str c)))
                  (nth (:fields info) (dec k) nil)))
              (:ctors (get-in ctx [:tenv dty])))))))

(declare index-inside?)

(defn- list-element-type
  "The element type of a (Vec T), or of a tail's {:writ/elems T}; nil
  otherwise."
  [ty]
  (cond (and (seq? ty) (= 'Vec (first ty))) (second ty)
        (and (map? ty) (:writ/elems ty)) (:writ/elems ty)
        :else nil))

(defn- part-index
  "The index call t of f reads: 0 for first, 1 for second, k for (nth x k)
  on a literal k.  nil otherwise."
  [t f i]
  (case f
    first (when (= 3 (count t)) 0)
    second (when (= 3 (count t)) 1)
    nth (when (and (= 4 (count t)) (t/int-lit? i)) (second i))
    nil))

(defn- call-term-type
  "term-type of a call: a part of a Tuple, a record's value at a key, an
  element nth takes from a vector or a tail or from a list the index is
  inside, or a field of a data value."
  [ctx t]
  (let [[_ f x i] t
        ty (term-type ctx x)
        k (part-index t f i)
        nth? (and (= 'nth f) (= 4 (count t)))]
    (cond
      (and ty (seq? ty) (= 'Tuple (first ty)) k (< -1 k (dec (count ty)))) (nth ty (inc k))
      (and (= 'get f) (= 4 (count t)) (record-type? ty) (= :lit (head i)) (contains? ty (second i)))
      (get ty (second i))
      (and nth? (list-element-type ty)) (list-element-type ty)
      ;; a list the index is inside holds an element there: it is not nil
      (and nth? (seq? ty) (= 'List (first ty)) (index-inside? ctx x i))
      (second ty)
      (and k (not= 'get f)) (data-field-type ctx x k ty)
      :else nil)))

(defn term-type
  "The type of term t when its form says it: a variable's own, a list of
  a tail's elements, an element nth takes from a vector or a tail (nth
  throws, rather than give anything else; a (List T) may be nil, and nth
  of nil is nil, unless the facts put the index inside it), a part of a
  Tuple, whose length is fixed, and a record's value at one of its keys.  nil otherwise; never from a fn's
  signature."
  [ctx t]
  (cond
    (symbol? t) (get-in ctx [:types t])
    (and (= :sq (head t)) (symbol? (second t))) (some->> (get-in ctx [:types (second t)]) :writ/elems (list 'List))
    (not= :call (head t)) nil
    :else (call-term-type ctx t)))

(defn tuple-part-type
  "The type of (first x), (second x) or (nth x k) for a term x of a Tuple
  type, or of (get x k) for a record x, or nil."
  [ctx t]
  (when (and (= :call (head t)) (contains? '#{first second nth get} (second t)))
    (term-type ctx t)))

(defn- int-lookup?
  "Is t a lookup in a map of integers, with an integer default, or at a
  key the facts say it holds?"
  [ctx t]
  (and (= :call (head t)) (= 'get (second t)) (<= 4 (count t) 5)
       (let [ty (term-type ctx (nth t 2))]
         (and (seq? ty) (= 'Map (first ty)) (contains? int-types (nth ty 2 nil))))
       (if (= 5 (count t))
         (int-term? ctx (nth t 4))
         (true? (get (:facts ctx) [:call 'contains? (nth t 2) (nth t 3)])))))

(defn- int-arithmetic?
  "Is t integer arithmetic: a sum of a list of integers, a division by a
  nonzero literal, or a product, and the like, of integers, (* (evaluate
  a env) (evaluate b env))?"
  [ctx t]
  (or (and (= :call (head t)) (= 'apply (second t)) (= [:cfn '+] (nth t 2 nil))
           (int-elems? ctx (nth t 3 nil)))
      (division? ctx t)
      (and (= :call (head t)) (contains? '#{* max min abs} (second t))
           (seq (drop 2 t)) (every? #(int-term? ctx %) (drop 2 t)))))

(defn int-term?
  "Is t known to be an integer?  Literals, linear forms, counts, variables
  typed Nat or Int, and their parts of a Tuple, and a term a fact,
  hypothesis or proved lemma says is an integer?.  Nothing else is
  trusted: not even a fn's signature."
  [ctx t]
  (or (t/int-lit? t)
      (contains? #{:lin} (head t))
      (and (symbol? t) (contains? int-types (get-in ctx [:types t])))
      (contains? int-types (tuple-part-type ctx t))
      (and (= :call (head t)) (= 'count (second t)))
      (int-lookup? ctx t)
      (int-arithmetic? ctx t)
      (and (contains? #{:app :call} (head t)) (proved-integer? ctx t))))

(declare proved-nat?)

(defn- nat-atom? [ctx a]
  (or (and (symbol? a) (= 'Nat (get-in ctx [:types a])))
      (= 'Nat (tuple-part-type ctx a))
      (and (= :call (head a)) (= 'count (second a)))
      (and (= :app (head a)) (proved-nat? ctx a))))

(defn nat-term?
  "Is integer term a known to be at least 0: a count, a variable or a
  record's field typed Nat, or a call proved to give a Nat?"
  [ctx a]
  (boolean (nat-atom? ctx a)))

(defn lin-of
  "{:c const :m {atom coef}} for an integer term, else nil."
  [ctx x]
  (cond
    (t/int-lit? x) {:c (second x) :m {}}
    (= :lin (head x)) {:c (second x) :m (into {} (nth x 2))}
    (int-term? ctx x) {:c 0 :m {x 1}}
    :else nil))


(defn all-int? [ctx xs] (every? #(int-term? ctx %) xs))

(defn fixed-int
  "The integer the facts pin integer atom a to, k*a + c = 0 with k
  dividing c, or nil."
  [ctx a]
  (some (fn [[f v]]
          (when (and (true? v) (= :ieq (head f)))
            (when-let [l (lin-of ctx (second f))]
              (when (= [a] (keys (:m l)))
                (let [k (get (:m l) a)]
                  (when (and (not (zero? k)) (zero? (rem (:c l) k)))
                    (- (quot (:c l) k))))))))
        (:facts ctx)))
(defn all-num-lits? [xs] (every? #(and (t/lit? %) (number? (second %))) xs))

;; --- deciding conditions ---------------------------------------------------------


(defn- division-bounds
  "What is known of a division atom, as constraints c + sum k*x >= 0.
  With |k| - 1 = j: (mod n k) is 0..j for k > 0 and -j..0 for k < 0;
  (rem n k) is -j..j; and n - k*(quot n k), the remainder, is -j..j."
  [ctx a]
  (when (division? ctx a)
    (let [[_ f n [_ k]] a
          j (dec (abs k))
          between (fn [lf lo hi] [(lin+ lf {:c (- lo) :m {}}) (lin+ (lin* -1 lf) {:c hi :m {}})])
          self {:c 0 :m {a 1}}]
      (case f
        mod (if (pos? k) (between self 0 j) (between self (- j) 0))
        rem (between self (- j) j)
        quot (when-let [ln (lin-of ctx n)]
               (between (lin+ ln (lin* (- k) self)) (- j) j))))))

(declare ^:dynamic *provisional*)

(defn- fact-constraints
  "The integer facts in ctx as constraints, the atoms they mention, and
  what is known of those atoms: {:facts :atoms :nat :div}.  Kept in the
  context's :int-memo while its facts, hypotheses, lemmas and types are
  the ones it was worked out under, and no answer it rests on is
  provisional."
  [ctx]
  (let [memo (:int-memo ctx)
        under [(:facts ctx) (:ih ctx) (:lemmas ctx) (:types ctx)]
        hit (some-> memo deref (get ::fact-constraints))]
    (if (and hit (every? true? (map identical? (:under hit) under)))
      (:v hit)
      (let [facts (vec (for [[f v] (:facts ctx)
                             :when (true? v)
                             lf (case (head f)
                                  :le (when-let [e (lin-of ctx (second f))] [e])
                                  :ieq (when-let [e (lin-of ctx (second f))] [e (lin* -1 e)])
                                  nil)]
                         lf))
            atoms (vec (distinct (mapcat (comp keys :m) facts)))
            v {:facts facts :atoms atoms
               :nat (vec (for [a atoms :when (nat-atom? ctx a)] {:c 0 :m {a 1}}))
               :div (vec (mapcat #(division-bounds ctx %) atoms))}]
        (when (and memo (not *provisional*))
          (swap! memo assoc ::fact-constraints {:under under :v v}))
        v))))

(defn- known-constraints
  "The integer facts in ctx, as constraints c + sum k*x >= 0, with each
  Nat atom they or `extra` mention known to be at least 0."
  [ctx extra]
  (let [{:keys [facts atoms nat div]} (fact-constraints ctx)
        ;; the atoms of extra the facts do not mention, after theirs
        seen (set atoms)
        more (remove seen (distinct (mapcat (comp keys :m) extra)))]
    (concat facts
            nat (for [a more :when (nat-atom? ctx a)] {:c 0 :m {a 1}})
            div (mapcat #(division-bounds ctx %) more))))

(declare decide-le*)

(defn decide-le
  "true / false / nil for 0 <= d, from its form, Nat atoms and the facts.
  Kept in the context's :int-memo, but not while an answer it rests on is
  provisional."
  [ctx d]
  (let [memo (:int-memo ctx)
        k [:le d]
        hit (some-> memo deref (find k))]
    (if hit
      (val hit)
      (let [r (decide-le* ctx d)]
        (when (and memo (not *provisional*)) (swap! memo assoc k r))
        r))))

(defn- decide-le*
  [ctx d]
  (let [lf (lin-of ctx d)]
    (when lf
      (let [{:keys [c m]} lf
            ks (vals m)
            m* (into {} (remove (comp zero? val)) m)]
        (cond
          (empty? m*) (<= 0 c)
          (and (every? #(nat-atom? ctx %) (keys m*)) (every? pos? (vals m*)) (>= c 0)) true
          (and (every? #(nat-atom? ctx %) (keys m*)) (every? neg? (vals m*)) (< c 0)) false
          :else
          (let [known (known-constraints ctx [lf])]
            (cond
              ;; d <= -1 contradicts what is known: 0 <= d
              (infeasible? (cons (lin+ (lin* -1 lf) {:c -1 :m {}}) known)) true
              ;; 0 <= d contradicts it: d < 0
              (infeasible? (cons lf known)) false
              :else nil)))))))

(defn decide-ieq [ctx d]
  (let [lf (lin-of ctx d)]
    (when lf
      (cond
        (empty? (remove (comp zero? val) (:m lf))) (zero? (:c lf))
        (contains? (:facts ctx) [:ieq d]) (get (:facts ctx) [:ieq d])
        (or (true? (decide-le ctx (lin->term (lin+ lf {:c -1 :m {}}))))
            (true? (decide-le ctx (lin->term (lin+ (lin* -1 lf) {:c -1 :m {}}))))) false
        :else nil))))

(defn- int-at-most?
  "Is integer a known to be at most integer b?"
  [ctx a b]
  (let [la (lin-of ctx a) lb (lin-of ctx b)]
    (and la lb (true? (decide-le ctx (lin->term (lin+ lb (lin* -1 la))))))))

(def ^:private ^:dynamic *index-check*
  "True while index-inside? decides a bound: the terms it reads are not
  typed by another such check, which would nest a decision per term."
  false)

(defn- index-inside?
  "Do the facts put index i inside x: 0 <= i < (count x)?"
  [ctx x i]
  (and (not *index-check*)
       (binding [*index-check* true]
         (let [li (lin-of ctx i)
               lc (lin-of ctx [:call 'count x])]
           (boolean (and li lc
                         (true? (decide-le ctx (lin->term li)))
                         (true? (decide-le ctx (lin->term (lin+ lc (lin* -1 (lin+ li {:c 1 :m {}}))))))))))))

(defn- bounded-by-fact
  "true when a fact bounds the comparison c, (< a x) or (<= a x) where x
  is not known to be an integer, from the same side: a <= a' and a fact
  a' <= x gives a <= x.  So it holds whatever number x is.  A strict c
  needs a strict fact: a double can round a < a' to equal."
  [ctx c]
  (when (and (= :call (head c)) (contains? '#{< <=} (second c)) (= 4 (count c)))
    (let [[_ op a x] c]
      (some (fn [[f v]]
              (when (and (true? v) (= :call (head f)) (contains? '#{< <=} (second f)) (= 4 (count f))
                         (or (= op '<=) (= (second f) '<)))
                (let [[_ _ a' x'] f]
                  (or (and (= x x') (not= a a') (int-at-most? ctx a a'))
                      (and (= a a') (not= x x') (int-at-most? ctx x' x))))))
            (:facts ctx)))))

(defn decide
  "The truth of condition c under ctx, or nil when it is open."
  [ctx c]
  (cond
    (= :le (head c)) (let [f (get (:facts ctx) c)] (if (some? f) f (decide-le ctx (second c))))
    (= :ieq (head c)) (decide-ieq ctx (second c))
    (contains? (:facts ctx) c) (get (:facts ctx) c)
    (bounded-by-fact ctx c) true
    :else nil))

(def seq-makers
  "clojure.core fns that always return a seq or vector object, which is
  truthy whatever it holds.  A lazy one is truthy before it is realised,
  so its elements must not be computed to decide it."
  '#{filter map concat rest cons list vector vec mapcat keep take drop reverse range
     mapv filterv subvec hash-map array-map hash-set assoc})

(def ^:private number-makers
  "clojure.core fns that return a number or throw: never nil or false."
  '#{inc dec + - * count quot rem mod max min abs})

(defn- makes-number?
  "Is call c's value a number, if it has one?  max and min of one argument
  give it back, whatever it is, and + and * of nil alone give nil."
  [[_ f & args]]
  (and (contains? number-makers f)
       (or (not (contains? '#{max min + *} f)) (some? (next args)))))

(defn- nil-fact
  "false when a fact says c is nil: (nil? c), or (some? c) false."
  [ctx c]
  (when (or (true? (get (:facts ctx) [:call 'nil? c]))
            (false? (get (:facts ctx) [:call 'some? c])))
    false))

(defn- truthy-type?
  "Is every value of ty truthy: never nil, never false?  A number, a
  string, a vector, a set, a map, a record or a datatype's value; not a
  Bool, a (List T), which may be nil, an (Opt T) or an Any."
  [ctx ty]
  (boolean
    (or (contains? '#{Nat Int String Char Keyword Symbol Float Double Float! Double!} ty)
        (and (seq? ty) (contains? '#{Vec Set Map Tuple} (first ty)))
        (record-type? ty)
        (and (symbol? ty) (map? (get-in ctx [:tenv ty])) (:ctors (get-in ctx [:tenv ty]))
             (not (:tvar (get-in ctx [:tenv ty]))))
        (and (seq? ty) (symbol? (first ty)) (:ctors (get-in ctx [:tenv (first ty)]))))))

(declare truthiness*)

(defn truthiness
  "true / false for a term whose truthiness is settled, else nil.  An if
  whose branches agree has their truthiness without its test being run:
  a lazy seq's elements can hide behind such an if, and computing them
  could throw where the seq, unrealised, would not."
  [ctx c]
  (if (truthy-type? ctx (term-type ctx c))
    true
    (truthiness* ctx c)))

(defn- decided-or-nil-fact
  "c's truth as decided, else false when a fact says it is nil."
  [ctx c]
  (let [d (decide ctx c)] (if (some? d) d (nil-fact ctx c))))

(defn- truthiness-of-form
  "truthiness of c by its form."
  [ctx c]
  (case (head c)
    :nil false
    :lit (not (false? (second c)))
    ;; a linear form is an integer: truthy
    (:sq :fn :cfn :dfn :lin) true
    :if (let [a (truthiness ctx (nth c 2)) b (truthiness ctx (nth c 3))]
          (when (and (some? a) (= a b)) a))
    :call (if (or (contains? seq-makers (second c)) (makes-number? c)
                  (int-term? ctx c))
            true
            (decided-or-nil-fact ctx c))
    ;; a call of a definition that a fact or a law says is an integer, or
    ;; a value of a data type, a vector
    :app (if (or (int-term? ctx c) (data-type-of-term ctx c nil))
           true
           (decided-or-nil-fact ctx c))
    (decided-or-nil-fact ctx c)))

(defn- truthiness* [ctx c]
  ;; a condition the facts hold as it stands, (if c (not d) true) among them
  (let [f (get (:facts ctx) c ::none)]
    (if (boolean? f)
      f
      (truthiness-of-form ctx c))))

;; --- equality ------------------------------------------------------------------

(def ^:private float-free-types
  "The scalar types whose values hold no NaN: writ's plain types range over
  values without NaN, as its generators do (a Double or an Any is never
  ##NaN), so a law over Any says nothing about a NaN.  A ! type -- Double!,
  Float!, Any! -- takes NaN in, and a record is open: the keys it does not
  name may hold anything, a NaN among them (writ-c7d.111).  A NaN the code
  computes, (/ 0.0 0.0), is another matter: float-free? keeps to terms that
  only pick and arrange parts of the law's values."
  '#{Nat Int Bool String Keyword Symbol Char Unit Any Float Double})

(defn- float-free-type?
  "seen: the data types already being checked; a field of one of them is
  float-free if the rest of the type is."
  ([ctx ty] (float-free-type? ctx ty #{}))
  ([ctx ty seen]
   (cond
     (contains? float-free-types ty) true
     ;; a type variable ranges over the values of some type
     (and (symbol? ty) (:tvar (get-in ctx [:tenv ty]))) true
     (contains? seen ty) true
     (and (seq? ty) (contains? '#{List Vec} (first ty))) (float-free-type? ctx (second ty) seen)
     (and (seq? ty) (contains? '#{Map Set Tuple Opt} (first ty))) (every? #(float-free-type? ctx % seen) (rest ty))
     ;; a record's other keys may hold a NaN
     (record-type? ty) false
     (and (map? ty) (:writ/elems ty)) (float-free-type? ctx (:writ/elems ty) seen)
     (and (symbol? ty) (get-in ctx [:tenv ty]))
     (every? (fn [[_ c]] (every? #(float-free-type? ctx % (conj seen ty)) (:fields c)))
             (:ctors (get-in ctx [:tenv ty])))
     :else false)))

(declare boolean-term? has-type? truthiness)

(def ^:private selecting-fns
  "clojure.core fns whose value is made of parts of their data arguments
  and nothing else: no float in, no float out.  A fn argument only picks
  which parts."
  '#{filter remove concat list vector vec cons rest next seq take drop reverse
     sort distinct butlast first second last nth subvec filterv
     get keys vals hash-map array-map assoc dissoc merge})

(defn vector-arg?
  "Is term a guaranteed to evaluate to a Clojure vector?"
  [ctx a]
  (or (= :vector (t/sq-kind a))
      (let [ty (term-type ctx a)] (and (seq? ty) (= 'Vec (first ty))))
      (true? (get (:facts ctx) [:call 'vector? a]))
      (and (= :call (head a)) (contains? '#{vector vec mapv filterv subvec} (second a)))
      (and (= :call (head a)) (contains? '#{conj assoc update} (second a))
           (<= 3 (count a)) (vector-arg? ctx (nth a 2)))
      (and (= :call (head a)) (= 'into (second a))
           (or (= 2 (count a)) (and (<= 3 (count a)) (vector-arg? ctx (nth a 2)))))
      (and (= :if (head a)) (vector-arg? ctx (nth a 2)) (vector-arg? ctx (nth a 3)))))

(defn vector-params-ok?
  "Do arguments args satisfy every vector-specialized parameter of def d?"
  [ctx {:keys [params vector-params]} args]
  (or (empty? vector-params)
      (and (= (count params) (count args))
           (every? (fn [[p a]] (or (not (contains? vector-params p)) (vector-arg? ctx a)))
                   (map vector params args)))))

(declare int-valued?)

(defn- app-int-valued?
  "int-valued? of a call of a definition, guarding any vector-specialized params."
  [ctx t seen]
  (let [[_ f & args] t
        d (get-in ctx [:defs f])]
    (boolean
      (and (:params d) (:body d) (= (count args) (count (:params d)))
           (vector-params-ok? ctx d args)
           (or (contains? seen f)
               (int-valued? ctx (t/subst (:body d) (zipmap (:params d) args))
                            (conj seen f)))))))

(defn- call-int-valued?
  "int-valued? of a call of a core fn."
  [ctx t seen]
  (let [f (second t)]
    (cond
      (= 'writ.prove.term/strict f) (int-valued? ctx (nth t 3) seen)
      ;; a lookup in a map of integers is one or nil, and arithmetic on nil throws
      (= 'get f) (let [ty (term-type ctx (nth t 2 nil))]
                   (and (seq? ty) (= 'Map (first ty)) (contains? int-types (nth ty 2 nil))))
      (contains? '#{* + - inc dec quot rem mod max min abs} f)
      (and (seq (drop 2 t)) (every? #(int-valued? ctx % seen) (drop 2 t)))
      :else false)))

(defn- int-valued?
  "Is term t an integer: int-term? knows it, or it is integer arithmetic,
  linear or not, on such terms, or a choice between such terms, or a call
  of a definition whose body, on the call's arguments, is one.  Inside
  that body a call of a definition already being read, seen, is taken to
  be an integer: it says what every value the definition returns is, as
  a recursive call is read by float-free?; a call that never returns
  gives no value to be anything else.  A throw gives none either."
  ([ctx t] (int-valued? ctx t #{}))
  ([ctx t seen]
   (or (int-term? ctx t)
       (and (= :call (head t)) (call-int-valued? ctx t seen))
       (= :bottom (head t))
       (and (= :if (head t)) (int-valued? ctx (nth t 2) seen) (int-valued? ctx (nth t 3) seen))
       (and (= :app (head t)) (app-int-valued? ctx t seen)))))

(declare float-free?)

(defn- fold-float-free?
  "float-free? of a call of f on args that folds or maps a fn over a
  collection, or nil when it is no such call: what a fn literal makes of
  float-free elements, a picking core fn mapped over them, or a fold whose
  step makes its value of the accumulator's and the element's parts."
  [ctx f args env seen]
  (let [ff? #(float-free? ctx % env seen)]
    (cond
      (and (contains? '#{map mapcat keep} f) (= 2 (count args)) (= :fn (head (first args)))
           (= 1 (count (second (first args)))))
      (let [[[_ ps body] coll] args]
        (and (ff? coll) (float-free? ctx body (into env ps) seen)))
      (= 'range f) (every? ff? args)
      (and (contains? '#{map mapcat keep} f) (= 2 (count args)) (= :cfn (head (first args)))
           (contains? selecting-fns (second (first args))))
      (ff? (second args))
      (and (= 'reduce f) (= 3 (count args)) (= :fn (head (first args)))
           (= 2 (count (second (first args)))))
      (let [[[_ ps body] init coll] args]
        (and (ff? init) (ff? coll)
             (float-free? ctx body (into env ps) seen)))
      :else false)))

(defn- call-float-free?
  "float-free? of a call of a core fn."
  [ctx x env seen]
  (let [ff? #(float-free? ctx % env seen)
        [_ f & args] x]
    (cond
      (= 'writ.prove.term/strict f) (ff? (second args))
      ;; an index or a count only picks which parts: a NaN one
      ;; would throw
      (contains? '#{nth get subvec} f) (ff? (first args))
      (contains? '#{take drop} f) (ff? (second args))
      ;; arithmetic on integers makes an integer, never a NaN
      (and (contains? '#{* + - inc dec quot rem mod max min abs} f) (seq args)
           (every? #(int-valued? ctx %) args))
      true
      (contains? selecting-fns f)
      (every? ff? (remove #(contains? #{:fn :cfn :dfn} (head %)) args))
      :else (fold-float-free? ctx f args env seen))))

(defn- app-float-free?
  "float-free? of a definition's value, on float-free arguments, when its
  body makes it of their parts; a recursive call is taken to, which holds
  of every value the definition returns."
  [ctx x env seen]
  (let [[_ f & args] x
        d (get-in ctx [:defs f])]
    (if (:params d)
      (and (= (count args) (count (:params d)))
           (every? #(float-free? ctx % env seen) args)
           (or (contains? seen f)
               (float-free? ctx (:body d) (set (:params d)) (conj seen f))))
      ;; a fn with no definition to read -- one the spec assumes a
      ;; signature for -- by its contract: a value of a scalar
      ;; type other than a float
      (boolean (some #(has-type? ctx % x) '[String Keyword Symbol Char Bool Int])))))

(defn float-free?
  "Can this term's value hold no NaN?  Then two syntactically equal terms
  are =; with a NaN inside, Clojure's = says they are not.  Only the
  law's values and what is picked from them qualify, and literals other
  than ##NaN: arithmetic on floats can make a NaN of none.  A value
  built only by picking and arranging parts of float-free values -- a
  filter, a concat, a fold that does no more, a definition that does no
  more -- has none either."
  ([ctx x] (float-free? ctx x #{} #{}))
  ([ctx x env seen]
   (let [ff? #(float-free? ctx % env seen)]
     (cond
       (int-term? ctx x) true
       (boolean-term? x) true
       (symbol? x) (or (contains? env x) (float-free-type? ctx (get-in ctx [:types x])))
       :else
       (case (head x)
         :nil true
         :bottom true
         :lit (not (and (float? (second x)) (Double/isNaN (second x))))
         :sq (ff? (second x))
         :enil true
         :econs (and (ff? (nth x 1)) (ff? (nth x 2)))
         :eapp (and (ff? (nth x 1)) (ff? (nth x 2)))
         :elems (ff? (second x))
         :if (and (ff? (nth x 2)) (ff? (nth x 3)))
         :call (call-float-free? ctx x env seen)
         :app (app-float-free? ctx x env seen)
         false)))))

(defn- never-nan-type?
  "Is no value of type ty ##NaN itself: a collection, a record, a value of
  a data type, or a scalar of a type with no NaN?  A type this does not
  know -- a refinement's name, a type variable -- may be a ! type."
  [ctx ty]
  (cond
    (nil? ty) false
    (kind/nan-type? ty) false
    (symbol? ty) (or (contains? float-free-types (symbol (name ty)))
                     (boolean (seq (:ctors (get-in ctx [:tenv ty])))))
    (seq? ty) (and (symbol? (first ty)) (contains? '#{List Vec Set Map Tuple Index} (symbol (name (first ty)))))
    (map? ty) true
    :else (kind/literal-type? ty)))

(defn- part-types
  "The types of the parts -- elements, keys and values -- every value of
  collection type ty holds, or nil where ty does not say them all: a
  record does not, its other keys holding anything."
  [ty]
  (cond
    (and (seq? ty) (contains? '#{List Vec Set} (first ty)) (= 2 (count ty))) [(second ty)]
    (and (seq? ty) (= 'Map (first ty)) (= 3 (count ty))) (vec (rest ty))
    (and (seq? ty) (= 'Tuple (first ty))) (vec (rest ty))
    (and (map? ty) (:writ/elems ty)) [(:writ/elems ty)]
    :else nil))

(defn- nan-free-part-type?
  "Is no value of type ty, read where it is stored, a ##NaN itself: one
  that holds none (float-free-type?), or one object of a type never ##NaN,
  = to itself whatever it holds?"
  [ctx ty]
  (and (some? ty) (or (float-free-type? ctx ty) (never-nan-type? ctx ty))))

(declare whole? whole-elems?)

(defn- parts-whole?
  "Is every part of the value of term c -- each element, key and value --
  wherever c is read, one object stored there, or a value with no NaN, so
  that the parts two reads of c give are = one by one?  A law's variable
  whose type says its parts are such; nil; a literal of whole parts."
  [ctx c]
  (cond
    (= :nil (head c)) true
    (symbol? c) (and (not (:generalized? ctx))
                     (boolean (some->> (get-in ctx [:types c]) part-types seq
                                       (every? #(nan-free-part-type? ctx %)))))
    (= :sq (head c)) (whole-elems? ctx (second c))
    (= :if (head c)) (and (parts-whole? ctx (nth c 2)) (parts-whole? ctx (nth c 3)))
    :else (float-free? ctx c)))

(defn- whole-elems?
  "whole? of each element of elements term e."
  [ctx e]
  (if (symbol? e)
    (parts-whole? ctx e)
    (case (head e)
    :enil true
    :econs (and (whole? ctx (nth e 1)) (whole-elems? ctx (nth e 2)))
    :eapp (and (whole-elems? ctx (nth e 1)) (whole-elems? ctx (nth e 2)))
    :elems (parts-whole? ctx (second e))
    false)))

(defn- picked-type
  "The type of what (get c k) or (nth c i), and the like, picks from c, a
  term of type ty, nil aside: a record's at a key it names, a part's of a
  collection whose parts are of one type."
  [ctx t]
  (let [[_ f c i] t
        ty (term-type ctx c)]
    (cond
      (and (= 'get f) (record-type? ty) (= :lit (head i)) (contains? ty (second i))) (get ty (second i))
      (and (= 'get f) (seq? ty) (= 'Map (first ty))) (nth ty 2 nil)
      (and (seq? ty) (contains? '#{List Vec} (first ty))) (second ty)
      :else nil)))

(defn- whole-pick?
  "whole? for a call picking a part out of collection c."
  [ctx x c]
  (or (parts-whole? ctx c)
      (and (whole? ctx c) (nan-free-part-type? ctx (picked-type ctx x)))))

(defn- whole-call?
  "whole? of a call that arranges or picks parts: conj, cons, assoc onto a
  collection whose parts are whole, of whole values; a part picked from
  a collection, the part's type never a NaN itself."
  [ctx x]
  (let [[_ f & args] x
        w? #(whole? ctx %)]
    (cond
      (= 'writ.prove.term/strict f) (w? (second args))
      (contains? '#{vector list hash-set} f) (every? w? args)
      (and (= 'conj f) (seq args)) (and (parts-whole? ctx (first args)) (every? w? (rest args)))
      (and (= 'cons f) (= 2 (count args))) (and (w? (first args)) (parts-whole? ctx (second args)))
      (and (= 'assoc f) (odd? (count args)))
      (and (parts-whole? ctx (first args)) (every? w? (rest args)))
      (and (contains? '#{get nth} f) (<= 2 (count args) 3))
      (and (whole-pick? ctx x (first args)) (every? w? (drop 2 args)))
      (and (contains? '#{first second last peek} f) (= 1 (count args)))
      (whole-pick? ctx x (first args))
      :else false)))

(defn whole?
  "Is term x = to itself, wherever it is read twice, though the two reads
  may make two objects?  It holds no NaN (float-free?); or it is one of the
  law's variables, of a type that is never ##NaN itself: one object, and =
  meets the same object first, whatever it holds -- an open record's other
  keys included; or it only arranges such values and picks them out of
  each other -- [m], (conj ms m), (get mm k) -- so each read is made of the
  same objects, and = meets them part by part (writ-c7d.122).  A value
  built anew of a record's entries is not: (assoc m :a 2) twice is two
  maps, and a NaN under another key makes them unequal.  Nor is a variable
  of a generalised goal, which stands for a call at each place it is: each
  place may be an object of its own."
  [ctx x]
  (or (float-free? ctx x)
      (and (symbol? x) (not (:generalized? ctx)) (never-nan-type? ctx (get-in ctx [:types x])))
      (case (head x)
        :sq (whole-elems? ctx (second x))
        :if (and (whole? ctx (nth x 2)) (whole? ctx (nth x 3)))
        :call (whole-call? ctx x)
        false)))

(defn self-equal?
  "Is term x = to itself, wherever it is read twice (whole?)?"
  [ctx x]
  (whole? ctx x))

(defn exact-scalar?
  "A value = compares by identity of value: two of them are = exactly when
  they are the same, and = to a third agrees with either."
  [v]
  (or (keyword? v) (string? v) (boolean? v) (char? v) (symbol? v) (integer? v)))

(defn- known-literal
  "The exact literal term t is known to equal, from the facts."
  [ctx t]
  (first (for [[c v] (:facts ctx)
               :when (and (true? v) (= :call (head c)) (= '= (second c)) (= 3 (count (rest c)))
                          (= t (nth c 2)) (= :lit (head (nth c 3))) (exact-scalar? (second (nth c 3))))]
           (second (nth c 3)))))

(defn- nan-lit? [t] (and (= :lit (head t)) (float? (second t)) (Double/isNaN (second t))))

(defn- floatless-data?
  "Does data type d hold no float in any field of any constructor?  A
  field of the type itself, or of one being looked through, holds what
  the type does."
  ([ctx d] (floatless-data? ctx d #{}))
  ([ctx d seen]
   (let [info (get-in ctx [:tenv d])]
     (and (:ctors info) (empty? (:params info))
          (every? (fn [[_ c]]
                    (every? (fn [f] (or (contains? (conj seen d) f)
                                        (contains? '#{Nat Int Bool String Char Keyword Symbol Unit} f)
                                        (and (symbol? f) (floatless-data? ctx f (conj seen d)))))
                            (:fields c)))
                  (:ctors info))))))

(defn- floatless-type?
  "Does type ty hold no float anywhere: no Float, Double or Any in it?"
  [ty]
  (cond
    (symbol? ty) (contains? '#{Nat Int Bool String Char Keyword Symbol Unit} ty)
    (seq? ty) (and (contains? '#{List Vec Set Map Tuple Opt} (first ty)) (every? floatless-type? (rest ty)))
    ;; a record's other keys may hold a float
    (record-type? ty) false
    (and (map? ty) (:writ/elems ty)) (floatless-type? (:writ/elems ty))
    :else false))

(defn- no-float-source?
  "Can term t hold no float at all: every variable it names (a fn
  literal's own parameters aside) of a type with none, no float literal,
  and no division, which can make a float of integers?"
  [ctx t]
  (let [subs (t/subterms t)
        bound (set (mapcat (fn [x] (when (= :fn (head x)) (second x))) subs))]
    (and (not-any? #(and (= :lit (head %)) (float? (second %))) subs)
         (not-any? #(and (= :call (head %)) (= '/ (second %))) subs)
         ;; a defn's value is made in its body, unread here
         (not-any? #(= :app (head %)) subs)
         (every? (fn [v] (or (contains? bound v)
                             (let [ty (get-in ctx [:types v])] (and ty (floatless-type? ty)))))
                 (t/vars t)))))

(defn reflexive?
  "Is term x = to itself wherever it is read: self-equal?, or it can hold
  no float at all (no-float-source?)."
  [ctx x]
  (or (self-equal? ctx x) (no-float-source? ctx x)))

(defn- part-of-literal?
  "Is variable x an element of literal seq t, or of a literal seq among
  its elements -- a part of t's value, not merely named in it?"
  [x t]
  (when-let [es (and (= :sq (head t)) (t/elems-list (second t)))]
    (boolean (some #(or (= x %) (part-of-literal? x %)) es))))

(defn- seq-equality
  "= of two seq terms, a and b."
  [ctx a b]
  (let [ea (second a) eb (second b)]
    (cond
      (and (= :enil (head ea)) (= :enil (head eb))) [:lit true]
      (and (= :enil (head ea)) (= :econs (head eb))) [:lit false]
      (and (= :econs (head ea)) (= :enil (head eb))) [:lit false]
      (and (= :econs (head ea)) (= :econs (head eb)))
      [:if [:call '= (nth ea 1) (nth eb 1)]
           [:call '= [:sq (nth ea 2)] [:sq (nth eb 2)]]
           [:lit false]]
      ;; the same float-free elements first: the rest decides
      (and (= :eapp (head ea)) (= :eapp (head eb)) (= (nth ea 1) (nth eb 1))
           (float-free? ctx (nth ea 1)))
      [:call '= [:sq (nth ea 2)] [:sq (nth eb 2)]]
      (and (= a b) (self-equal? ctx a)) [:lit true]
      :else nil)))

(defn- constructor-of-known-tag?
  "Is b a constructor literal whose tag a, a value of a data type, is
  known to have, with one element per field?"
  [ctx a b]
  (let [es (t/elems-list (second b))
        dty (data-type-of-term ctx a (term-type ctx a))]
    (and dty (= :lit (head (first es))) (keyword? (second (first es)))
         (= (second (first es)) (known-tag ctx a dty))
         (some (fn [[c info]] (and (= (second (first es)) (keyword (str c)))
                                   (= (count (:fields info)) (dec (count es)))))
               (:ctors (get-in ctx [:tenv dty]))))))

(defn- equality*
  "equality's rules after those on the terms' forms alone."
  [ctx a b]
  (let [ha (head a) hb (head b)]
    (cond
      ;; a value is never one of its own proper parts: (= [:add a b] b) is
      ;; false, every value being finite
      (or (and (symbol? b) (part-of-literal? b a))
          (and (symbol? a) (part-of-literal? a b)))
      [:lit false]
      ;; a data value against a constructor literal, its tag known to be
      ;; that one: field by field, (= s [:num (nth s 1)])
      (and (not= :sq ha) (= :sq hb) (t/elems-list (second b))
           (constructor-of-known-tag? ctx a b))
      (reduce (fn [acc [i e]] [:if [:call '= [:call 'nth a [:lit i]] e] acc [:lit false]])
              [:lit true]
              (reverse (map-indexed (fn [i e] [(inc i) e]) (rest (t/elems-list (second b))))))
      ;; a value of a data type with no float in it: (= (simplify x) (simplify x))
      (and (= a b) (some->> (data-type-of-term ctx a (term-type ctx a)) (floatless-data? ctx))) [:lit true]
      ;; a literal goes second, so a fact and a test of it are one term
      (and (= :lit ha) (not= :lit hb)) [:call '= b a]
      ;; a term known to equal one exact literal is not another
      (and (= :lit hb) (exact-scalar? (second b)))
      (when-let [v (known-literal ctx a)]
        [:lit (= v (second b))])
      ;; = is symmetric: of two other terms, the one that prints first goes
      ;; first, so (= m n) and (= n m) are one term, and a fact of one
      ;; decides the other
      (and (not= :lit ha) (not= :lit hb) (pos? (compare (pr-str a) (pr-str b))))
      [:call '= b a]
      :else nil)))

(defn- value-equality
  "equality's rules on integers, on terms that can hold no NaN, and on
  the tags of data values, and then equality*."
  [ctx a b]
  (let [ha (head a) hb (head b)]
    (cond
      (and (int-term? ctx a) (int-term? ctx b))
      [:ieq (lin-neg-canon (lin+ (lin-of ctx a) (lin* -1 (lin-of ctx b))))]
      (and (= a b) (self-equal? ctx a)) [:lit true]
      ;; no float anywhere it could come from: its variables are of types
      ;; without one, and it has no float literal and no division
      (and (= a b) (no-float-source? ctx a)) [:lit true]
      ;; the tag of a data value is one of its type's constructors': when
      ;; the facts rule out every other, it is this one
      (and (= :call ha) (= 'first (second a)) (= 3 (count a)) (= :lit hb) (keyword? (second b))
           (some? (tag-equality ctx a (second b))))
      (tag-equality ctx a (second b))
      :else (equality* ctx a b))))

(defn equality [ctx a b]
  (let [ha (head a) hb (head b)]
    (cond
      ;; nothing is = to NaN, NaN included
      (or (nan-lit? a) (nan-lit? b)) [:lit false]
      (and (= :lit ha) (= :lit hb)) [:lit (= (second a) (second b))]
      (and (= :nil ha) (= :nil hb)) [:lit true]
      (and (= :nil ha) (contains? #{:lit :sq} hb)) [:lit false]
      (and (= :nil hb) (contains? #{:lit :sq} ha)) [:lit false]
      (or (and (= :lit ha) (= :sq hb)) (and (= :sq ha) (= :lit hb))) [:lit false]
      (and (= :sq ha) (= :sq hb)) (seq-equality ctx a b)
      :else (value-equality ctx a b))))

(declare match-term)

(defn- loops?
  "Would rewriting x to y only put x back inside a bigger term?"
  [x y]
  (and (not= x y) (some #(= x %) (t/subterms y))))

(def ^:private sublist-fns
  "clojure.core fns whose value is a seq of some of their list's elements,
  never nil: (fn ... xs), xs last."
  '#{drop take rest filter remove reverse filterv vec distinct})

(defn- elem-type
  "The element type of a list term, when its form says it: a variable of a
  list type or a tail of one, or a sublist of such a term.  [T non-nil?]."
  [ctx u]
  (let [ty (if (symbol? u) (get-in ctx [:types u]))]
    (cond
      (and (seq? ty) (contains? '#{List Vec} (first ty))) [(second ty) (= 'Vec (first ty))]
      (and (= :sq (head u)) (symbol? (second u)) (:writ/elems (get-in ctx [:types (second u)])))
      [(:writ/elems (get-in ctx [:types (second u)])) true]
      (and (= :call (head u)) (contains? sublist-fns (second u)) (<= 3 (count u)))
      (when-let [[el] (elem-type ctx (last u))] [el true])
      :else nil)))

(defn- seq-form-has-type?
  "Does sequence/sublist term u have (List T) or (Vec T) type ty?
  Vec requires u to be a proven vector (vector-arg?)."
  [ctx ty u]
  (when (and (seq? ty) (contains? '#{List Vec} (first ty)))
    (let [el (second ty)]
      (and (or (= 'List (first ty)) (vector-arg? ctx u))
           (or (and (= :sq (head u)) (symbol? (second u))
                    (= {:writ/elems el} (get-in ctx [:types (second u)])))
               (and (= :call (head u))
                    (let [[t non-nil?] (elem-type ctx u)]
                      (and (= t el) (or non-nil? (= 'List (first ty)))))))))))

(defn- form-has-type?
  "Does u's form give it type ty: a part its form types, a call of a fn
  whose return type is taken at its word, a tail of a list of ty's
  elements, or a sublist of one?"
  [ctx ty u]
  (or ;; a part its form types: a constructor's field, (nth s 1) an Expr
      ;; where s is a :neg
      (and (vector? u) (not (symbol? u)) (= ty (term-type ctx u)))
      ;; a call of a fn whose return type is taken at its word
      (and (= :app (head u)) (= ty (get-in ctx [:trusted-rets (second u)]))
           (if-let [used (:trusted-used ctx)]
             (do (swap! used conj (second u)) true)
             true))
      (seq-form-has-type? ctx ty u)))

(defn- recognized-type?
  "Is u of type ty by what ty's recognizer, or for Int and Nat the
  integer reasoning, says of it?  (Vec T) also requires u to be a proven
  vector (vector-arg?)."
  [ctx ty u]
  (case ty
    Int (int-term? ctx u)
    Nat (and (int-term? ctx u)
             (true? (truthiness ctx (normalize ctx [:call '<= [:lit 0] u]))))
    (when (or (not (and (seq? ty) (= 'Vec (first ty)))) (vector-arg? ctx u))
      (let [c (get-in ctx [:recognizers :checks ty])]
        (cond (= :any c) true
              (nil? c) false
              :else (true? (truthiness ctx (normalize ctx (t/subst c {'%x u})))))))))

(defn has-type?
  "Is term u known to be of type ty?  A variable of that type is; an
  integer term is an Int, and a Nat when it is not negative; anything else
  is when the type's recognizer, applied to it, rewrites to true.  A type
  with no recognizer (a set, a map) takes only a variable of its own."
  [ctx ty u]
  (boolean
    (or (= ty (get-in ctx [:types u]))
        (form-has-type? ctx ty u)
        (recognized-type? ctx ty u))))

(defn- evaluated-once?
  "Is v evaluated at most once in each of terms ts: named once, and not in
  a fn literal, which may run many times?"
  [v ts]
  (every? (fn [t]
            (let [subs (t/subterms t)]
              (and (<= (count (filter #(= v %) subs)) 1)
                   (not-any? #(and (= :fn (head %)) (contains? (t/vars %) v)) subs))))
          (remove nil? ts)))

(defn- one-object?
  "May a law's variable v, of type ty, proved of every value of ty, be
  read as term u here?  The proof took v to be one object, and = meets the
  same object first; u stands for an object at each place it is put, so u
  must be one object itself (a variable, outside a generalised goal), or
  hold no NaN, where which object it is cannot matter, or be made only of
  such, each place reading the same objects (whole?).  Or v is evaluated
  once in each of the rule's sides and hypothesis (once?): then each is
  what it is of one object, u's value there, and the two sides' values
  are = as they are of v -- u's value is put afresh at each place anyway."
  [ctx ty u once?]
  (or once?
      (and (some? ty) (float-free-type? ctx ty))
      ;; a fn is never compared by the proof (= of fns is outside)
      (contains? #{:fn :cfn :dfn} (head u))
      (and (seq? ty) (= '-> (first ty)))
      ;; one object, or made only of objects each place reads the same
      (whole? ctx u)))

(defn- typed?
  "Do the terms bindings m give a rule's variables have the variables'
  types, and may the rule read each of them (one-object?)?"
  ([ctx types m] (typed? ctx types m nil))
  ([ctx types m rule]
   (and (every? (fn [[v ty]] (or (not (contains? m v)) (has-type? ctx ty (get m v)))) types)
        (every? (fn [[v u]] (one-object? ctx (get types v) u
                                         (and rule (evaluated-once? v ((juxt :lhs :rhs :hyp) rule)))))
                m))))

(defn- holds-reading?
  "Does h, the hypothesis of a rule that would rewrite x, hold under ctx?
  It is read with x as it stands (:reading): h may hold x itself, and to
  rewrite x there would ask whether h holds again, without end."
  [ctx x h]
  (let [ctx* (cond-> (update ctx :reading (fnil conj #{}) x)
               (some #(= x %) (t/subterms h))
               (assoc :memo (atom {}) :stuck (atom #{}) :int-memo (atom {})))]
    (true? (truthiness ctx* (normalize ctx* h)))))

(def ^:private returns-check
  "writ.prove.returns.check/instance-returns?, which reads what this
  namespace knows and so requires it: found when first called."
  (delay (requiring-resolve 'writ.prove.returns.check/instance-returns?)))

(defn- instance-returns?
  "Does law, that a rule rewriting x is made from, return at the arguments
  m gives its variables?  A contract is of no law: its rule says what a
  value is, where there is one."
  [ctx x law m]
  (or (nil? law) (@returns-check ctx x (t/subst law m))))

(defn ih-rewrite
  "Rewrite x by an induction hypothesis.  One with free variables (its
  law quantified over them as well) matches x as a pattern, and holds
  only for their declared types, which its hypothesis states."
  [ctx x]
  (some (fn [{:keys [hyp lhs rhs vars types law]}]
          ;; a hypothesis whose left side is a bare variable would match
          ;; every term; it has nothing to rewrite
          (when-let [m (when-not (symbol? lhs)
                         (if (seq vars)
                           (let [m (match-term lhs x vars)] (when (and m (typed? ctx types m {:lhs lhs :rhs rhs :hyp hyp})) m))
                           (when (= x lhs) {})))]
            (let [hyp (some-> hyp (t/subst m))
                  y (t/subst rhs m)]
              ;; a rewrite to x itself changes nothing
              (when (and (not= x y)
                         (not (loops? x y))
                         (or (nil? hyp) (holds-reading? ctx x hyp))
                         (instance-returns? ctx x law m))
                (swap! (:used-ih ctx) inc)
                y))))
        (when-not (contains? (:reading ctx) x) (:ih ctx))))

(defn match-term
  "Bindings of pattern variables `vs` that make `pat` equal to x, or nil."
  ([pat x vs] (match-term pat x vs {}))
  ([pat x vs m]
   (cond
     (nil? m) nil
     (and (symbol? pat) (contains? vs pat)) (p/bind m pat x)
     ;; fn literals match up to the names of their parameters
     (and (= :fn (head pat)) (= :fn (head x)) (= (count (second pat)) (count (second x))))
     (match-term (t/subst (nth pat 2) (zipmap (second pat) (second x))) (nth x 2) vs m)
     (and (vector? pat) (vector? x) (= (count pat) (count x)))
     (or (p/match-parts #(match-term %1 %2 vs %3) pat x m)
         ;; = is symmetric, and a literal is put second, so (= ?id (f x))
         ;; is also (= (f x) 0)
         (when (and (= :call (head pat)) (= '= (second pat)) (= 4 (count pat))
                    (= :call (head x)) (= '= (second x)))
           (some->> m (match-term (nth pat 3) (nth x 2) vs) (match-term (nth pat 2) (nth x 3) vs))))
     (= pat x) m
     :else nil)))

(declare ih-rewrite lemma-rewrite)

(def ^:dynamic *provisional*
  "True while a question about a term is being worked out with a
  provisional answer to it in place, to stop a loop: nothing worked out
  then is memoised, since it may rest on that answer."
  false)

(defn- provisionally
  "(f), with k's answer taken to be false in memo while it runs.  The
  answer is kept only when no outer question was open, for then it rests
  on nothing provisional."
  [memo k f]
  (let [outer *provisional*
        _ (some-> memo (swap! assoc k false))
        r (binding [*provisional* true] (f))]
    (if outer
      (some-> memo (swap! dissoc k))
      (some-> memo (swap! assoc k r)))
    r))

(defn- rule-root
  "The head of term t, and the fn a call names: what a rule's left side
  and a term it matches share.  nil for a left side that could match a
  term of any head -- a variable, or a call of a fn named by one."
  [t]
  (when (vector? t)
    (if (contains? #{:call :app} (head t))
      (when-not (pvar? (second t)) [(head t) (second t)])
      [(head t)])))

(defn inert-rule?
  "Does rule rewrite every term it matches to that term itself?  Its
  sides are the same, and a match binds every variable of its left side
  to the part of the term where it stands -- except inside a fn literal,
  matched up to its parameters' names, or an =, matched either way
  round.  Such a rule never rewrites anything."
  [{:keys [lhs rhs]}]
  (and (= lhs rhs)
       (not-any? #(or (= :fn (head %)) (and (= :call (head %)) (= '= (second %))))
                 (t/subterms lhs))))

(defn index-rules
  "Rules by the root of their left side, each list in the rules' order,
  with the rules that could match any root in their places.  An inert
  rule is left out: trying it would only check its types."
  [rules]
  (let [rules (remove inert-rule? rules)
        any? #(nil? (rule-root (:lhs %)))]
    {:any (filterv any? rules)
     :by (into {} (for [k (distinct (keep (comp rule-root :lhs) rules))]
                    [k (filterv #(or (any? %) (= k (rule-root (:lhs %)))) rules)]))}))

(defn- rules-for
  "The lemma rules of ctx whose left side could match a term of root k
  (a head, and the fn a call names), in their order."
  [ctx k]
  (let [{:keys [any by]} @(:lemma-index ctx)]
    (get by k any)))

(def asked-limit
  "The most terms a search notes lemmas were tried on; past it, it notes
  :writ.prove.rewrite/too-many, and any lemma might have changed it."
  50000)

(defn- asked!
  "Note, in ctx's :asked, that lemmas were tried on term x: a lemma whose
  left side matches none of the terms noted could not have changed the
  search."
  [ctx x]
  (when-let [a (:asked ctx)]
    (let [s @a]
      (when-not (contains? s x)
        (swap! a #(if (< (count %) asked-limit) (conj % x) (conj % :writ.prove.rewrite/too-many)))))))

(defn- proved-integer?
  "Does a fact, an induction hypothesis or a proved lemma say (integer? t)?"
  [ctx t]
  (let [memo (:int-memo ctx)
        hit (some-> memo deref (get t))]
    (if (some? hit)
      hit
      (let [q [:call 'integer? t]]
        (provisionally memo t
          #(boolean (or (true? (get (:facts ctx) q))
                        (= [:lit true] (ih-rewrite ctx q))
                        (= [:lit true] (lemma-rewrite ctx q)))))))))

(defn- nat-rule-holds?
  "Does lemma rule, a contract's, say (<= 0 t), its hypothesis holding
  here?  Another lemma's may throw at t, and is read by lemma-rewrite."
  [ctx t {:keys [vars hyp lhs rhs name types law]}]
  (when (and (nil? law) (= [:lit true] rhs) (= :call (head lhs))
             (= '<= (second lhs)) (= [:lit 0] (nth lhs 2 nil)) (= 4 (count lhs)))
    (when-let [m (match-term (nth lhs 3) t vars)]
      ;; a law's hypothesis must hold here too
      (when (and (typed? ctx types m {:lhs lhs :rhs rhs :hyp hyp})
                 (or (nil? hyp) (true? (truthiness ctx (normalize ctx (t/subst hyp m))))))
        (swap! (:lemmas-used ctx) conj name)
        true))))

(defn- proved-nat?
  "Does a proved contract or law say (<= 0 t), its hypothesis holding
  here?  A contract's rule is kept as written, (<= 0 (f ?x)) to true, so
  it is read here, where t is an atom of a linear form, not by
  rewriting."
  [ctx t]
  (let [memo (:int-memo ctx)
        k [:nat t]
        hit (some-> memo deref (get k))]
    (if (some? hit)
      hit
      (provisionally memo k
        #(do
           (asked! ctx [:writ.prove.rewrite/nat t])
           (boolean
             (some (fn [rule] (nat-rule-holds? ctx t rule))
                   (rules-for ctx [:call '<=]))))))))

(defn- conjuncts
  "The parts of a normalised conjunction: (if a b false) and (if a b a),
  the shapes `and` lowers to."
  [h]
  (if (and (= :if (head h)) (or (= [:lit false] (nth h 3)) (= (nth h 1) (nth h 3))))
    (concat (conjuncts (nth h 1)) (conjuncts (nth h 2)))
    [h]))

(defn- bind-free
  "Every extension of bindings m that gives the variables of hyp that the
  left side left unbound a value from the facts: a part of hyp that
  mentions one is matched against a fact known to be true, the way ACL2
  binds a hypothesis's free variables.  Parts that are integer
  comparisons go last: their linear form orders terms by name, so they
  are checked once bound, not matched."
  [ctx hyp vars m]
  (let [unbound? (fn [m c] (some #(and (contains? vars %) (not (contains? m %))) (t/vars c)))
        [plain arith] ((juxt remove filter) #(contains? #{:le :ieq} (head %)) (conjuncts hyp))
        facts (t/sort-printed (for [[f v] (:facts ctx) :when (true? v)] f))]
    (letfn [(go [m cs]
              (if-let [c (first cs)]
                (if (unbound? m c)
                  (mapcat #(some-> (match-term c % vars m) (go (rest cs))) facts)
                  (go m (rest cs)))
                [m]))]
      (go m (concat plain arith)))))

(declare boolean-term?)

(def ^:private ^:dynamic *bool-check*
  "True while a rule that holds only of booleans asks whether its term is one."
  false)

(defn- instance-holds?
  "Does h, an instance of a lemma's hypothesis for rewriting x, have a
  value for each of the lemma's variables vars, and hold under ctx?"
  [ctx x vars h]
  (and (not-any? #(contains? vars %) (t/vars h))
       (holds-reading? ctx x h)))

(defn lemma-rewrite
  "Rewrite x by an earlier proved law: its left side matched against x,
  its hypothesis, instantiated, normalised to true here.  A variable of
  the hypothesis the left side does not bind is bound from the facts.
  The law holds only at its own types, so each term its variables take
  must be shown to be of the variable's type."
  [ctx x]
  (asked! ctx x)
  (some (fn [{:keys [vars hyp lhs rhs name types bool-only law]}]
          (when-let [m0 (and (or (not bool-only)
                                 (boolean-term? x)
                                 ;; asking whether x is a boolean rewrites (boolean? x),
                                 ;; which must not ask again
                                 (and (not *bool-check*)
                                      (binding [*bool-check* true] (has-type? ctx 'Bool x))))
                             (match-term lhs x vars))]
            (some (fn [m]
                    (when (and (every? #(contains? m %) (t/vars rhs)) (typed? ctx types m {:lhs lhs :rhs rhs :hyp hyp}))
                      (let [y (t/subst rhs m)]
                        (when (and (not= x y)
                                   (not (loops? x y))
                                   (or (nil? hyp) (instance-holds? ctx x vars (t/subst hyp m)))
                                   (instance-returns? ctx x law m))
                          (swap! (:lemmas-used ctx) conj name)
                          y))))
                  (if (and hyp (some #(and (contains? vars %) (not (contains? m0 %))) (t/vars hyp)))
                    (bind-free ctx hyp vars m0)
                    [m0]))))
        (when-not (contains? (:reading ctx) x)
          (rules-for ctx (if (contains? #{:call :app} (head x)) [(head x) (second x)] [(head x)])))))

(def ^:private boolean-fns
  '#{writ.prove.term/same number? fn? = not= not < <= > >= empty? zero? pos? neg? even? odd? nil? some? true? false? every? boolean})

(defn boolean-term?
  "Does t return true or false, never another value?  Only then is an
  assumed test the value true or false: (seq xs) assumed true is not true."
  [t]
  (case (head t)
    (:le :ieq) true
    :lit (boolean? (second t))
    :call (if (= 'writ.prove.term/strict (second t))
            (boolean-term? (nth t 3))
            (or (contains? boolean-fns (second t))
                ;; apply of a comparison
                (and (= 'apply (second t)) (= :cfn (head (nth t 2 nil)))
                     (contains? '#{< <= > >= =} (second (nth t 2))))))
    false))

(def ^:private boolean-defs
  "Definition name -> whether it returns only true or false."
  (atom {}))

(defn- boolean-app?
  "Is x a call of a definition that returns only true or false: its body
  an if-tree whose every leaf is a boolean, or a call of such a
  definition, itself included?  Then a fact of the call is its value,
  (simplified? s) given true is true, and it is not unfolded to be read
  again."
  [ctx x]
  (and (= :app (head x))
       (let [nm (second x)
             body? (fn body? [b seen]
                     (case (head b)
                       :if (and (body? (nth b 2) seen) (body? (nth b 3) seen))
                       :call (if (= 'writ.prove.term/strict (second b))
                               (body? (nth b 3) seen)
                               (boolean-term? b))
                       :app (or (contains? seen (second b))
                                (let [d (get-in ctx [:defs (second b)])]
                                  (and (:params d) (body? (:body d) (conj seen (second b))))))
                       (boolean-term? b)))
             cached (get @boolean-defs nm ::none)]
         (if (not= ::none cached)
           cached
           (let [d (get-in ctx [:defs nm])
                 v (boolean (and (:params d) (body? (:body d) #{nm})))]
             (swap! boolean-defs assoc nm v)
             v)))))

(defn boolean-valued?
  "Does x give true or false and nothing else: a boolean term, a call of a
  boolean definition, or an if of two such?  (if c (not d) true), the
  shape an implication takes, is one, and a fact of it is its value."
  [ctx x]
  (or (boolean-term? x)
      (boolean-app? ctx x)
      (and (= :if (head x)) (boolean-valued? ctx (nth x 2)) (boolean-valued? ctx (nth x 3)))))
