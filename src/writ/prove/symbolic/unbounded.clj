(ns writ.prove.symbolic.unbounded
  "Maps and vectors of unknown size: the uninterpreted fns they are
  built of, the template an element read of one is, slices of a vector, and
  the views that walk every entry."
  (:require [writ.kind :as kind]
            [writ.prove.symbolic.state :refer [give-up! fresh! define! code! fold]]
            [writ.prove.symbolic.value :refer [ctype-of lit-value identified give-up-on-nan! union-of
                                               merge-values]]))

(declare template amap-of of-shape? seqv-of)

;; --- maps of any size -------------------------------------------------------------
;;
;; A map of unknown size -- a variable of type (Map K V) or (Index :k R) -- is
;; McCarthy's array read as uninterpreted fns, as SMT solvers reduce the
;; theory of arrays: its base says, for each key, whether the key is in it
;; (a predicate of the key) and what it holds there (a value of type V whose
;; every scalar part is an uninterpreted fn of the key).  What the code does
;; to it is a chain of stores on the base, newest last: [g k p v], when
;; formula g holds, key k is in the map exactly when p holds, and holds v.
;; A lookup reads the chain from its newest store down to the base, so a
;; read over a write is an if on whether the keys are equal; two maps over
;; one base are equal when they agree at every key either chain stores, since
;; everywhere else both read the base (extensionality).  All of it is
;; integer arithmetic and uninterpreted fns, the solver's own theory, so its
;; certificates are checked as any others.

(defn uf!
  "The uninterpreted fn (kind :fn) or predicate (:pred) of n integer
  arguments standing for the part at path of the values of map base b: one
  symbol per base and path."
  [st b path kind n]
  (let [k [(:id b) path kind]]
    (or (get-in @st [:ufs k])
        (let [f (fresh! st kind)]
          (swap! st #(-> % (assoc-in [:ufs k] f) (assoc-in [:decls f] [kind n])))
          f))))

(defn plain-type [ty]
  (cond (symbol? ty) (symbol (name ty))
        (seq? ty) (apply list (map #(if (symbol? %) (symbol (name %)) %) ty))
        :else ty))

(defn- uf-at
  "The uninterpreted fn (kind :fn) or predicate (:pred) of map base b at
  part path, applied to integer terms args."
  [st b path kind args]
  (into [(if (= :pred kind) :papp :app) (uf! st b path kind (count args))] args))

(defn- seq-template
  "template, for a type that is a list: (Tuple ...), (Opt T), (Vec T),
  (List T), (Map K V) or (Index :k R)."
  [st b path ty args]
  (cond
    (and (seq? ty) (= 'Tuple (first ty)))
    {:vec (vec (map-indexed (fn [i t] (template st b (conj path i) t args)) (rest ty))) :kind :vector}
    (and (seq? ty) (= 'Opt (first ty)) (= 2 (count ty)))
    (let [here (uf-at st b (conj path :some) :pred args)]
      (union-of st [[[:not here] {:nil true}] [here (template st b (conj path :val) (second ty) args)]]))
    (and (seq? ty) (= 'Vec (first ty)))
    (seqv-of st {:id [(:id b) path] :args args} (second ty) :vector)
    (and (seq? ty) (= 'List (first ty))) (do (give-up-on-nan! (second ty)) {:opaque (uf-at st b path :fn args)})
    (and (seq? ty) (or (= 'Map (first ty)) (kind/index-type? ty)))
    (amap-of st {:id [(:id b) path] :args args} ty)
    :else (give-up! (str "a map of unknown size holding values of type " (pr-str ty)))))

(defn record-type?
  "Is ty a record type, a map of its keys to their types?  A key is a
  keyword, or another literal: {\"c1\" Int \"c2\" Int} is a record of two
  string keys, and {1 String} one of an integer key, read as the keys a
  writ type names (writ.spec.prop's conformer).  {} names none."
  [ty]
  (and (map? ty) (every? #(or (keyword? %) (kind/literal-type? %)) (keys ty))))

(defn- call-base?
  "Is base id the value of a call, or a part of one?  Each call returns
  an object of its own: two calls of one fn on one argument are equal
  values, but not one object."
  [id]
  (and (vector? id) (or (= :call (first id)) (call-base? (first id)))))

(defn- record-template
  "template, for a record type ty."
  [st b path ty args]
  (identified
   {:map (vec (for [[k kt] (sort-by (comp str key) ty)
                    :let [opt? (and (seq? kt) (= 'Opt (first (plain-type kt))))]]
                [(if opt? (uf-at st b (conj path k :in) :pred args) true)
                 (lit-value st k)
                 (template st b (conj path k) kt args)]))
    ;; the keys its record does not name, the same at the same key
    :rest (uf-at st b (conj path :rest) :fn args)}
   ;; the object a variable's map or vector holds there
   (not (or (:no-ident @st) (call-base? (:id b))))))

(defn- recursive-data?
  "Does data type ty reach itself through its constructors' field types?"
  [tenv ty]
  (letfn [(mentions [seen t]
            (let [t (plain-type t)]
              (cond
                (= t ty) true
                (and (symbol? t) (get-in tenv [t :ctors]) (not (contains? seen t)))
                (let [seen (conj seen t)]
                  (some #(mentions seen %) (mapcat :fields (vals (get-in tenv [t :ctors])))))
                (seq? t) (some #(mentions seen %) (rest t))
                (map? t) (some #(mentions seen %) (vals t))
                :else false)))]
    (boolean (some #(mentions #{ty} %) (mapcat :fields (vals (get-in tenv [ty :ctors])))))))

(defn- any-template
  "template, for Any: an integer, constant, boolean, nil, or opaque value."
  [st b path args]
  (let [tag (uf-at st b (conj path :tag) :fn args)]
    (swap! st update :defs conj [:<= 0 tag 7])
    (union-of st [[[:= tag 0] {:int (uf-at st b (conj path :int) :fn args)}]
                  [[:= tag 1] {:const (uf-at st b (conj path :kw) :fn args) :ctype :keyword}]
                  [[:= tag 2] {:const (uf-at st b (conj path :sym) :fn args) :ctype :symbol}]
                  [[:= tag 3] {:const (uf-at st b (conj path :str) :fn args) :ctype :string}]
                  [[:= tag 4] {:const (uf-at st b (conj path :char) :fn args) :ctype :char}]
                  [[:= tag 5] {:bool (uf-at st b (conj path :bool) :pred args)}]
                  [[:= tag 6] {:nil true}]
                  [[:= tag 7] {:opaque (uf-at st b (conj path :opaque) :fn args)}]])))

(defn- data-template
  "template, for a non-recursive parameterless data type ty in (:tenv @st)."
  [st b path ty args]
  (let [tenv (:tenv @st)
        d (get tenv ty)
        ctors (sort-by str (keys (:ctors d)))]
    (when (recursive-data? tenv ty)
      (give-up! (str "the recursive data type " ty)))
    (let [ctor-val (fn [c]
                     (let [fields (get-in d [:ctors c :fields])]
                       {:vec (into [{:const (code! st (keyword (str c))) :ctype :keyword}]
                                   (map-indexed (fn [j ft] (template st b (conj path c j) ft args))
                                                fields))
                        :kind :vector}))]
      (if (= 1 (count ctors))
        (ctor-val (first ctors))
        (let [tag (uf-at st b (conj path :ctor) :fn args)]
          (swap! st update :defs conj [:<= 0 tag (dec (count ctors))])
          (union-of st (map-indexed (fn [i c] [[:= tag i] (ctor-val c)]) ctors)))))))

(defn template
  "The value of type ty that map base b holds at the key whose integer
  terms are args, at part path of the base's values: each scalar part an
  uninterpreted fn of args, and the facts its type gives -- a Nat at least
  0 -- among the definitions, which the formula assumes."
  [st b path ty args]
  (let [ty (plain-type ty)]
    (cond
      (= 'Int ty) {:int (uf-at st b path :fn args)}
      (= 'Nat ty) (let [x (uf-at st b path :fn args)] (swap! st update :defs conj [:<= 0 x]) {:int x})
      (= 'Bool ty) {:bool (uf-at st b path :pred args)}
      (contains? '#{Keyword String Char Symbol} ty)
      {:const (uf-at st b path :fn args) :ctype ('{Keyword :keyword String :string Char :char Symbol :symbol} ty)}
      (= 'Any ty) (any-template st b path args)
      (kind/literal-type? ty) (lit-value st ty)
      ;; a choice of literals of one kind: one of them, as a variable of it is
      (and (seq? ty) (= 'Or (first ty)) (next ty) (some (fn [p] (every? p (rest ty))) [integer? keyword? string?]))
      (let [x (uf-at st b path :fn args) ls (rest ty)]
        (swap! st update :defs conj (into [:or] (for [l ls] [:= x (if (integer? l) l (code! st l))])))
        (if (integer? (first ls)) {:int x} {:const x :ctype (ctype-of (first ls))}))
      (and (record-type? ty) (seq ty))
      (record-template st b path ty args)
      (and (symbol? ty) (seq (get-in (:tenv @st) [ty :ctors])) (empty? (:params (get (:tenv @st) ty))))
      (data-template st b path ty args)
      :else (seq-template st b path ty args))))

(defn- record-field-type [r k]
  (let [r (plain-type r)] (when (map? r) (get r k))))

(defn amap-of
  "A map of unknown size of type ty, (Map K V) or (Index :k R), over base b."
  [_ b ty]
  (let [ty (plain-type ty)]
    (if (kind/index-type? ty)
      (let [{k :key r :of} (kind/index-parts ty)
            kt (or (record-field-type r k)
                   (give-up! (str "an index of records that do not name its key " k)))]
        {:amap {:base b :stores [] :kt kt :vt r :index k}})
      (do (give-up-on-nan! (nth ty 1) (nth ty 2))
          {:amap {:base b :stores [] :kt (nth ty 1) :vt (nth ty 2)}}))))

(defn key-terms
  "The integer terms of value x as a key of type kt, or nil when x is no
  value of kt, and so is in no map of keys of kt."
  [st x kt]
  (let [kt (plain-type kt)]
    (cond
      (contains? '#{Int Nat} kt) (when (contains? x :int) [(:int x)])
      (contains? '#{Keyword String Char Symbol} kt)
      (when (and (contains? x :const)
                 (or (nil? (:ctype x))
                     (= (:ctype x) ('{Keyword :keyword String :string Char :char Symbol :symbol} kt))))
        [(:const x)])
      (and (seq? kt) (= 'Tuple (first kt)))
      (when (and (:vec x) (= (count (:vec x)) (count (rest kt))))
        (let [ps (map #(key-terms st %1 %2) (:vec x) (rest kt))]
          (when (every? some? ps) (vec (apply concat ps)))))
      :else (give-up! (str "a map of unknown size keyed by " (pr-str kt))))))

(def max-gen
  "How deep instances nest: a quantified test met while instantiating
  another is one generation deeper, and only the first two are
  instantiated -- the matching depth an SMT solver bounds, so instances
  that make keys that make instances end."
  1)

;; --- sequences ------------------------------------------------------------------
;;
;; A vector of unknown length -- a variable of type (Vec T), or one a map of
;; unknown size holds -- is an array too: a base, whose length is an
;; uninterpreted fn of the base's arguments and whose element at index i is
;; a value of type T built of uninterpreted fns of the arguments and i.  A
;; value is a slice of the base, [off, off+len), and the known elements the
;; code conj'd after it: first and rest move the slice, conj adds after it,
;; count is the slice's length and the known elements', and some, every?,
;; filter and the like quantify over the slice's indices as a map's over
;; its keys.

(defn seq-len
  "The length of sequence base b, never negative."
  [st b]
  (let [k [(:id b) (:args b) :len]]
    (or (get-in @st [:base-reads k])
        (let [args (vec (:args b))
              l (into [:app (uf! st b [:len] :fn (count args))] args)]
          (swap! st #(-> % (update :defs conj [:<= 0 l]) (assoc-in [:base-reads k] l)))
          l))))

(defn loose-type
  "Type ty without what it says of a value beyond its shape: a Nat an Int,
  a choice of literals of one kind any of that kind, an index a map."
  [ty]
  (let [ty (plain-type ty)]
    (cond
      (= 'Nat ty) 'Int
      (record-type? ty) (into {} (map (fn [[k t]] [k (loose-type t)])) ty)
      (not (seq? ty)) ty
      (kind/index-type? ty) (let [{k :key r :of} (kind/index-parts ty)]
                              (list 'Map (loose-type (record-field-type r k)) (loose-type r)))
      (= 'Or (first ty)) (cond (not (next ty)) ty
                               (every? integer? (rest ty)) 'Int
                               (every? keyword? (rest ty)) 'Keyword
                               (every? string? (rest ty)) 'String
                               :else ty)
      ;; a map keyed by literals is read by them
      (and (= 'Map (first ty)) (= 3 (count ty)) (not= 'Nat (plain-type (second ty))))
      (list 'Map (second ty) (loose-type (nth ty 2)))
      :else (apply list (first ty) (map loose-type (rest ty))))))

(defn- record-of-shape?
  "of-shape?, of a record type."
  [st v ty]
  (and (:map v)
       (every? (fn [[_ k _]] (integer? (or (:const k) (:int k)))) (:map v))
       (every? (fn [[k kt]]
                 (let [opt? (and (seq? kt) (= 'Opt (first kt)))
                       here (filter (fn [[p k2 _]] (and (not (false? p)) (= k2 (lit-value st k)))) (:map v))]
                   (and (or opt? (some (comp true? first) here))
                        (every? (fn [[_ _ x]] (of-shape? st x kt)) here))))
               ty)))

(defn- all-of-shape? [st xs ty]
  (every? #(of-shape? st % ty) xs))

(defn- tuple-of-shape?
  "of-shape?, of a (Tuple ...) of types tys."
  [st v tys]
  (and (:vec v) (= :vector (:kind v)) (= (count (:vec v)) (count tys))
       (every? true? (map #(boolean (of-shape? st %1 %2)) (:vec v) tys))))

(defn- vec-of-shape?
  "of-shape?, of a (Vec et)."
  [st v et]
  (or (and (:vec v) (= :vector (:kind v)) (all-of-shape? st (:vec v) et))
      (and (:seqv v) (= :vector (:kind (:seqv v)))
           (= et (loose-type (:et (:seqv v))))
           (all-of-shape? st (:sfx (:seqv v)) et))))

(defn- map-of-shape?
  "of-shape?, of a (Map K V) ty."
  [st v ty]
  (let [{:keys [kt vt index stores]} (:amap v)]
    (and (:amap v)
         (= ty (if index (list 'Map (loose-type kt) (loose-type vt)) (loose-type (list 'Map kt vt))))
         (all-of-shape? st (map second stores) (second ty))
         (all-of-shape? st (map #(nth % 3) (remove (comp false? #(nth % 2)) stores)) (nth ty 2)))))

(defn- unconstrained-type?
  "Does template for ty add no facts to :defs beyond its value's shape?"
  [tenv seen ty]
  (let [ty (plain-type ty)]
    (cond
      (contains? '#{Int Bool Keyword String Char Symbol Any} ty) true
      (kind/literal-type? ty) true
      (and (symbol? ty) (seq (get-in tenv [ty :ctors])) (empty? (:params (get tenv ty))))
      (and (not (contains? seen ty))
           (let [seen (conj seen ty)]
             (every? #(unconstrained-type? tenv seen %)
                     (mapcat :fields (vals (get-in tenv [ty :ctors]))))))
      (record-type? ty) (every? #(unconstrained-type? tenv seen %) (vals ty))
      (seq? ty)
      (case (first ty)
        (Tuple Opt Vec List) (every? #(unconstrained-type? tenv seen %) (rest ty))
        Map (and (= 3 (count ty)) (every? #(unconstrained-type? tenv seen %) (rest ty)))
        false)
      :else false)))

(defn- data-of-shape?
  "of-shape?, of a non-recursive parameterless data type ty."
  [st v ty]
  (let [tenv (:tenv @st)
        ctors (get-in tenv [ty :ctors])]
    (boolean
      (and (:vec v) (= :vector (:kind v)) (seq (:vec v))
           (let [[tag & fields] (:vec v)]
             (and (= :keyword (:ctype tag)) (integer? (:const tag))
                  (some (fn [[c info]]
                          (let [ftys (:fields info)]
                            (and (= (:const tag) (get (:codes @st) (keyword (str c))))
                                 (= (count fields) (count ftys))
                                 (every? #(unconstrained-type? tenv #{ty} %) ftys)
                                 (every? true? (map #(boolean (of-shape? st %1 (loose-type %2))) fields ftys)))))
                        ctors)))))))

(defn- scalar-of-shape?
  "of-shape?, of a type named by a symbol."
  [st v ty]
  (case ty
    Int (contains? v :int)
    Bool (contains? v :bool)
    (Keyword String Char Symbol)
    (= (:ctype v) ('{Keyword :keyword String :string Char :char Symbol :symbol} ty))
    Any (or (contains? v :int) (contains? v :const) (contains? v :bool) (:nil v) (contains? v :opaque))
    (if (and (seq (get-in (:tenv @st) [ty :ctors])) (empty? (:params (get (:tenv @st) ty))))
      (data-of-shape? st v ty)
      ;; of a type no template reads an element is never looked at
      true)))

(defn of-shape?
  "Is every value v may be one a template of loose-type ty can stand for?
  An element read of a base is of its type, so a base must not be said to
  hold a value that is not."
  [st v ty]
  (cond
    (= :bottom v) true
    (:union v) (all-of-shape? st (map second (:union v)) ty)
    (symbol? ty) (scalar-of-shape? st v ty)
    (kind/literal-type? ty) (= v (lit-value st ty))
    (record-type? ty) (record-of-shape? st v ty)
    :else (case (when (seq? ty) (first ty))
            Opt (or (:nil v) (of-shape? st v (second ty)))
            Tuple (tuple-of-shape? st v (rest ty))
            Vec (vec-of-shape? st v (second ty))
            Map (map-of-shape? st v ty)
            List (contains? v :opaque)
            false)))

(defn seqv-of
  "A vector of unknown length of elements of type et over base b, whole."
  [st b et kind]
  (give-up-on-nan! et)
  {:seqv {:base b :off 0 :len (seq-len st b) :sfx [] :kind kind :et et}})

(defn seq-elem
  "The element of sequence s's base at index term j."
  [st s j]
  (let [{:keys [base et]} (:seqv s)
        k [(:id base) (:args base) [:el j]]]
    (or (get-in @st [:base-reads k])
        (let [v (template st base [:el] et (conj (vec (:args base)) j))]
          (swap! st #(-> % (assoc-in [:base-reads k] v)
                         (cond-> (<= (:gen % 0) max-gen)
                           (-> (update-in [:ground (:id base) (:args base)] (fnil conj []) {:int j})
                               (update-in [:ground ::index []] (fnil conj []) {:int j})))))
          v))))

(defn seq-slice-has
  "The formula for 'index x of s's base is in its slice'."
  [s x]
  (let [{:keys [off len]} (:seqv s)]
    (if (contains? x :int)
      [:and [:<= off (:int x)] [:< (:int x) [:+ off len]]]
      false)))

(defn seq-count [s]
  (let [{:keys [len sfx]} (:seqv s)] (fold [:+ len (count sfx)])))

(defn within!
  "A variable for '0 <= i < n', the same one each time it is asked of the
  same i and n, so a value read on its path is known to be in range."
  [st i n]
  (let [k [:within (fold i) (fold n)]]
    (or (get-in @st [:term-names k])
        (let [v (define! st :bool [:and [:<= 0 i] [:< i n]])]
          (swap! st assoc-in [:term-names k] v)
          v))))

(defn seq-nth
  "[in-range value]: s's element at index term i, counting from its start."
  [st s i]
  (let [{:keys [off len sfx]} (:seqv s)
        in-base (within! st i len)
        from-sfx (reduce (fn [acc k]
                           (merge-values st (define! st :bool [:= i [:+ len k]]) (nth sfx k) acc))
                         :bottom (reverse (range (count sfx))))
        v (merge-values st in-base (seq-elem st s (fold [:+ off i])) from-sfx)]
    [(within! st i (seq-count s)) v]))

(defn seq-first [st s]
  (let [[in v] (seq-nth st s 0)] (merge-values st in v {:nil true})))

(defn- term-name!
  "A variable for integer term e, the same one each time e is named: a
  term that names another twice, named, stays small when it is built on."
  [st e]
  (let [e (fold e)]
    (if (or (symbol? e) (integer? e))
      e
      (or (get-in @st [:term-names e])
          (let [v (define! st :int e)]
            (swap! st assoc-in [:term-names e] v)
            v)))))

(defn seq-rest
  "s without its first element, a seq."
  [st s]
  (let [{:keys [off len sfx]} (:seqv s)
        ;; the test itself, not a name for it, so the rest of one slice is
        ;; the same term however often it is taken
        some? [:> len 0]]
    (if (empty? sfx)
      ;; the length is named: it reads len twice, and a rest of the rest
      ;; would read that twice again
      {:seqv (assoc (:seqv s) :off (term-name! st [:+ off [:ite some? 1 0]])
                    :len (term-name! st [:ite some? [:- len 1] 0]) :kind :seq)}
      (union-of st [[some? {:seqv (assoc (:seqv s) :off (fold [:+ off 1]) :len (fold [:- len 1]) :kind :seq)}]
                    [[:not some?] {:seqv (assoc (:seqv s) :len 0 :sfx (vec (rest sfx)) :kind :seq)}]]))))

(defn seq-last [st s]
  (let [{:keys [off len sfx]} (:seqv s)]
    (if (seq sfx)
      (peek sfx)
      (merge-values st (define! st :bool [:> len 0]) (seq-elem st s (fold [:- [:+ off len] 1])) {:nil true}))))

(defn seq-append
  "s with the known elements xs after it. Appending elements may introduce
  duplicates, so any :distinct mark on the sequence is cleared."
  [s xs]
  (if (seq xs)
    (update s :seqv #(-> % (update :sfx into xs) (dissoc :distinct)))
    s))

;; --- walking every entry of a map of unknown size ------------------------------

;;
;; (every? f (vals m)), (some f (keys m)), (filter f (vals m)) and the like
;; quantify over the keys m holds.  The vals, keys or entries of m are a view
;; of it, a pipeline of filters and maps applied to the entry at each key;
;; a quantified test over a view is a boolean b with two sides, as an SMT
;; solver reads a quantifier:
;;
;;   - b true: the test holds at each key the formula reads the map at --
;;     the keys a lookup, a store or another quantifier's witness names --
;;     instantiated there once the goal is read (the array property fragment
;;     of Bradley, Manna and Sipma, where these instances decide it)
;;   - b false: it fails at a key w, a fresh one, the witness
;;
;; Both sides hold of b taken as the test's truth, with w its failing key
;; when there is one, so a formula valid with them is valid of the code.

(defn view-of
  "A view of the elements of src, a map of unknown size or a vector of
  unknown length: a map's :vals, :keys or :entries, a vector's elements."
  [src proj]
  {:view {:src src :proj proj :steps []}})

(defn view-step [v step]
  (-> v (update-in [:view :steps] conj step) (update :view dissoc :kind)))

(defn as-view
  "x as a view: a map of unknown size as its entries, a vector of unknown
  length as its elements, a view as itself."
  [x]
  (cond (:view x) x
        (:amap x) (view-of x :entries)
        (:seqv x) (view-of x :vals)
        :else nil))

(def index-base
  "The base a range's keys are read at: every index any vector of unknown length is
  read at, every key a range's quantifier is instantiated or fails at, and every
  integer its body compares that key with (Bradley, Manna and Sipma's index set)."
  {:id ::index :args []})

(defn range-view
  "The integers from term l up to term h, as a view: (every? f (range l h)) and (some f
  (range l h)) quantify over them as over a vector's indices."
  [l h]
  {:view {:src {:range [l h]} :proj :vals :steps []}})

(defn note-index!
  "Integer term t, read as an index: a key of index-base, where a range's quantified
  facts are instantiated."
  [st t]
  (swap! st (fn [s] (cond-> s
                      (<= (:gen s 0) max-gen)
                      (update-in [:ground (:id index-base) (:args index-base)] (fnil conj []) {:int t})))))

(defn note-compare!
  "Integer terms a and b compared: when one is a range quantifier's key, the other is an
  index its facts are instantiated at, as an index guard's term is."
  [st a b]
  (let [ks (:range-keys @st)]
    (when (seq ks)
      (cond (contains? ks a) (note-index! st b)
            (contains? ks b) (note-index! st a)))))

(defn view-base
  "The base a view's keys are keys of, and their type."
  [v]
  (let [src (:src (:view v))]
    (cond (:amap src) [(:base (:amap src)) (:kt (:amap src))]
          (:range src) [index-base 'Int]
          :else [(:base (:seqv src)) 'Int])))

(defn one [c] [:ite c 1 0])

(defn contribution
  "What element e, there when c holds, adds to an aggregate: 1 to a count,
  its value to a sum.  An e that is no integer does not make the sum throw:
  it may not be there, and (apply + [nil]) is nil on Jolt."
  [kind c e]
  (cond (= :count kind) (one c)
        (false? c) 0
        (= :bottom e) (give-up! "a sum of elements that throw")
        (contains? e :int) [:ite c (:int e) 0]
        :else (give-up! "a sum of values not known to be integers")))

(defn plus? [f]
  (and (:named f) (= '+ (some-> (second (:named f)) name symbol))))
