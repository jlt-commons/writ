(ns writ.prove.symbolic.vars
  "The value of a variable of each type, and of a result no more is
  known of."
  (:require [writ.kind :as kind]
            [writ.prove.symbolic.state :refer [give-up! conj-all fresh! define! code! conj-f flat]]
            [writ.prove.symbolic.value :refer [ctype-of lit-value identified give-up-on-nan! union-of opaque?
                                               unknown! chars? opaque-count]]
            [writ.prove.symbolic.unbounded :refer [record-type? amap-of seqv-of]]))

(declare var-value unknown-value)

(defn witness-key
  "A fresh key of type kt."
  [st kt]
  (let [facts (atom [])
        w (var-value st facts kt (:tenv @st) 'witness)]
    (swap! st update :defs conj-all @facts)
    w))

;; --- variables ------------------------------------------------------------------

(defn- any-var-value
  "A variable of type Any: an integer, a constant, a boolean, nil, or
  something else, opaque -- every value is one of these, so a formula
  valid over the five holds of every value.  A constant is one of the four
  kinds, each its own alternative, so a symbol? or keyword? of it is
  decided with the kind."
  [st facts]
  (let [tag (fresh! st :int)]
    (swap! facts conj [:<= 0 tag 7])
    (union-of st [[[:= tag 0] {:int (fresh! st :int)}]
                  [[:= tag 1] {:const (fresh! st :int) :ctype :keyword}]
                  [[:= tag 2] {:const (fresh! st :int) :ctype :symbol}]
                  [[:= tag 3] {:const (fresh! st :int) :ctype :string}]
                  [[:= tag 4] {:const (fresh! st :int) :ctype :char}]
                  [[:= tag 5] {:bool (fresh! st :bool)}]
                  [[:= tag 6] {:nil true}]
                  [[:= tag 7] {:opaque (fresh! st :int)}]])))

(defn- record-var-value
  "A variable of record type ty: an entry per key, an (Opt T) key's there
  only when its flag says so; and keys the record does not name, unknown."
  [st facts ty tenv v]
  (identified
   {:map (vec (for [[k kt] (sort-by (comp str key) ty)
                    :let [opt? (and (seq? kt) (= 'Opt (first kt)))]]
                [(if opt? (fresh! st :bool) true)
                 (lit-value st k)
                 (var-value st facts kt tenv v)]))
    :rest (fresh! st :int)
    ;; true when it holds no key it does not name: a walk of every entry
    ;; is exact under it (walk!)
    :none (fresh! st :bool)}
   ;; the variable's own object
   (not (:no-ident @st))))

(defn- finite-literals
  "The values of a type that has finitely many, each a literal: Bool, a
  literal, or a choice of literals; nil for any other type."
  [ty]
  (cond (= 'Bool ty) [true false]
        (kind/literal-type? ty) [ty]
        (and (seq? ty) (= 'Or (first ty)) (next ty) (every? kind/literal-type? (rest ty))) (vec (distinct (rest ty)))
        :else nil))

(defn each-alt
  "Set membership test mem, of a value of one shape, for any value: of one
  of several alternatives, whether the one it is is in the set."
  [mem]
  (fn [x]
    (cond (= :bottom x) false
          (:union x) (into [:or false] (for [[g v] (:union x)] (conj-f g (mem v))))
          :else (mem x))))

(defn like?
  "May value x, of parts a predicate can take (flat), be = to one shaped
  like tmpl: a number is no keyword, nor is [1] 1, whatever terms they
  have."
  [tmpl x]
  (cond (contains? tmpl :int) (contains? x :int)
        (contains? tmpl :const) (and (contains? x :const)
                                     (if (and (:ctype tmpl) (:ctype x))
                                       (= (:ctype tmpl) (:ctype x))
                                       (give-up! "a constant of a kind not known, in a set")))
        (:vec tmpl) (and (some? (:vec x)) (= (count (:vec tmpl)) (count (:vec x)))
                         (every? true? (map like? (:vec tmpl) (:vec x))))
        :else false))

(defn- literal-equal
  "The formula for (= x l), l the value of a literal, x a value of any shape."
  [x l]
  (cond (opaque? x) (give-up! "comparing a value of type Any with a set's literal")
        (contains? l :const) (if (and (contains? x :const) (or (nil? (:ctype x)) (= (:ctype x) (:ctype l))))
                               [:= (:const x) (:const l)]
                               false)
        (contains? l :int) (if (contains? x :int) [:= (:int x) (:int l)] false)
        (contains? l :bool) (if (contains? x :bool) [:iff (:bool x) (:bool l)] false)
        (:nil l) (boolean (:nil x))
        :else (give-up! "a set's literal")))

(defn- literal-set-var-value
  "A variable of type (Set T), T a type of finitely many literals: each of
  them in it or not, a Boolean apiece, so a set of them is exactly the
  values it may hold, and its count, its members and what it is after a
  conj or a disj are all known."
  [st ls]
  (let [es (mapv (fn [l] [(fresh! st :bool) (lit-value st l)]) ls)]
    {:set {:mem (each-alt (fn [x] (into [:or false] (for [[g l] es] (conj-f g (literal-equal x l))))))
           :elems es
           ;; the variable's own object, which iterates in one order each
           ;; time it is walked (obj)
           :obj [(symbol (str "%obj" (:n (swap! st update :n inc)))) es]
           :distinct true
           :clj-set true
           :elem (second (first es))}}))

(defn- seq-set?
  "Is x a :set representation standing for a sequence rather than a Clojure set?"
  [x]
  (and (:set x) (not (:clj-set (:set x)))))

(defn may-match-tmpl?
  "Can symbolic value x possibly equal a value shaped like flattenable
  template tmpl?  Returns false only when x is provably disjoint from tmpl."
  [tmpl x]
  (cond
    (= :bottom x) false
    (:union x) (boolean (some #(may-match-tmpl? tmpl (second %)) (:union x)))
    (contains? tmpl :int) (contains? x :int)
    (contains? tmpl :const)
    (and (contains? x :const)
         (or (nil? (:ctype tmpl))
             (nil? (:ctype x))
             (= (:ctype tmpl) (:ctype x))))
    (:vec tmpl)
    (cond
      (:vec x) (and (= (count (:vec tmpl)) (count (:vec x)))
                    (every? true? (map may-match-tmpl? (:vec tmpl) (:vec x))))
      (or (contains? x :opaque)
          (:seqv x)
          (:view x)
          (contains? x :repeat)
          (seq-set? x)) true
      :else false)
    :else true))

(defn- set-var-value*
  "A variable of type (Set T): a predicate the solver knows nothing about."
  [st ty tenv v]
  (let [tmpl (var-value st (atom []) (second ty) tenv v)
        n (count (or (flat tmpl) (give-up! (str "a set of " (pr-str (second ty))))))
        p (fresh! st :pred)]
    (swap! st assoc-in [:decls p] [:pred n])
    {:set {:pred p
           :clj-set true
           :mem (each-alt
                 (fn [x]
                   (if-let [xs (flat x)]
                     (if (like? tmpl x) (into [:papp p] xs) false)
                     (if (may-match-tmpl? tmpl x)
                       (give-up! "membership test of an opaque or unbounded value in an unknown set")
                       false))))
           :elem tmpl}}))

(defn- set-var-value
  "A variable of type (Set T): a predicate the solver knows nothing about,
  or, of finitely many literals, which of them it holds."
  [st ty tenv v]
  (if-let [ls (finite-literals (second ty))]
    (literal-set-var-value st ls)
    (set-var-value* st ty tenv v)))

(defn- data-var-value
  "A variable of data type ty, one with no parameters: one of its
  constructors, the solver choosing which."
  [st facts ty tenv v]
  (let [ctors (sort-by str (keys (get-in tenv [ty :ctors])))
        tag (fresh! st :int)]
    (when (some (fn [c] (some #(= ty (if (symbol? %) (symbol (name %)) %))
                              (get-in tenv [ty :ctors c :fields])))
                ctors)
      (give-up! (str "the recursive data type " ty)))
    (swap! facts conj [:<= 0 tag (dec (count ctors))])
    (union-of st (map-indexed
                   (fn [i c]
                     [[:= tag i]
                      {:vec (into [{:const (code! st (keyword (str c))) :ctype :keyword}]
                                  (map #(var-value st facts % tenv v)
                                       (get-in tenv [ty :ctors c :fields])))
                       :kind :vector}])
                   ctors))))

(defn- literal-choice
  "A variable of type (Or l ...), its ls literals of one kind, integers,
  keywords or strings: one fresh variable, and the fact that it is one of
  them."
  [st facts ls]
  (let [x (fresh! st :int)]
    (swap! facts conj (into [:or] (for [l ls] [:= x (if (integer? l) l (code! st l))])))
    (if (integer? (first ls)) {:int x} {:const x :ctype (ctype-of (first ls))})))

(defn- or-var-value
  "A variable of type (Or A ...): a literal choice when its parts are
  literals of one kind, else one of its parts, the solver choosing which.
  A part symbolic evaluation cannot hold makes it a value of type Any,
  which takes in every value of the parts."
  [st facts ty tenv v]
  (let [as (rest ty)]
    (if (some (fn [p] (every? p as)) [integer? keyword? string?])
      (literal-choice st facts as)
      (let [gs (mapv (fn [_] (fresh! st :bool)) (butlast as))
            guard (fn [i] (conj-f (get gs i true) (reduce conj-f true (map (fn [g] [:not g]) (take i gs)))))
            parts (try (vec (map-indexed (fn [i a] [(guard i) (if (kind/literal-type? a) (lit-value st a) (var-value st facts a tenv v))])
                                         as))
                       (catch clojure.lang.ExceptionInfo e
                         (if (:writ.prove.symbolic/outside (ex-data e)) nil (throw e))))]
        (if parts
          (union-of st parts)
          (any-var-value st facts))))))

(defn- headed-var-value
  "var-value, for a type `(Head ...)`: a tuple, a choice or an optional, or
  nil when the head is none of those."
  [st facts ty tenv v]
  (case (first ty)
    ;; writ draws a tuple as a vector, and its shape test asks for one
    Tuple {:vec (mapv #(var-value st facts % tenv v) (rest ty)) :kind :vector}
    Or (when (next ty) (or-var-value st facts ty tenv v))
    ;; a T or nil
    Opt (when (= 2 (count ty))
          (let [c (fresh! st :bool)]
            (union-of st [[c {:nil true}] [[:not c] (var-value st facts (second ty) tenv v)]])))
    nil))

(defn- other-var-value
  "var-value, for a vector, list, map or set type, or a data type."
  [st facts ty tenv v]
  (cond
    ;; a vector of unknown length: opaque, but known to be a vector, so
    ;; (vector? v) is true of it and a law that only passes it along is
    ;; decided without its elements; reading them gives up, as for Any
    (and (seq? ty) (= 'Vec (first ty)))
    (seqv-of st {:id (symbol (str "%vec" (:n (swap! st update :n inc)))) :args []} (second ty) :vector)
    ;; any seq, nil among them: nil or an opaque seqable value, so nil? and
    ;; truthiness see both cases; reading its elements gives up
    (and (seq? ty) (= 'List (first ty)))
    (do (give-up-on-nan! (second ty))
        (let [c (fresh! st :bool)]
          (union-of st [[c {:nil true}]
                        [[:not c] {:opaque (fresh! st :int) :seqable true :elem-ty (second ty)}]])))
    ;; a map whose keys are of finitely many literals: each of them there or
    ;; not, a Boolean apiece, with a value of its type; no other key
    (and (seq? ty) (= 'Map (first ty)) (= 3 (count ty)) (finite-literals (second ty)))
    {:map (vec (for [k (finite-literals (second ty))]
                 [(fresh! st :bool) (lit-value st k) (var-value st facts (nth ty 2) tenv v)]))}
    ;; a map of unknown size: a base of its own
    (and (seq? ty) (or (and (= 'Map (first ty)) (= 3 (count ty))) (kind/index-type? ty)))
    (amap-of st {:id (symbol (str "%map" (:n (swap! st update :n inc)))) :args []} ty)
    (and (seq? ty) (= 'Set (first ty)))
    (set-var-value st ty tenv v)
    (and (symbol? ty) (get-in tenv [ty :ctors]) (empty? (:params (get tenv ty))))
    (data-var-value st facts ty tenv v)
    :else (give-up! (str "a variable `" v "` of type " (pr-str ty)))))

(defn- coll-var-value
  "var-value, for a type that is a list, a choice, or a data type."
  [st facts ty tenv v]
  (or (when (seq? ty) (headed-var-value st facts ty tenv v))
      (other-var-value st facts ty tenv v)))

(defn var-value
  "The value of a variable of type ty: fresh solver variables, and the
  facts its type gives, such as a Nat at least 0."
  [st facts ty tenv v]
  (let [ty (if (seq? ty) (apply list (map #(if (symbol? %) (symbol (name %)) %) ty))
               (if (symbol? ty) (symbol (name ty)) ty))]
    (cond
      (= 'Int ty) {:int (fresh! st :int)}
      (= 'Nat ty) (let [x (fresh! st :int)]
                    (swap! facts conj [:<= 0 x])
                    (swap! st assoc-in [:bounds x] [0 nil])
                    {:int x})
      (= 'Bool ty) {:bool (fresh! st :bool)}
      (contains? '#{Keyword String Char Symbol} ty)
      {:const (fresh! st :int) :ctype ('{Keyword :keyword String :string Char :char Symbol :symbol} ty)}
      (= 'Any ty) (any-var-value st facts)
      ;; a literal type holds its one value
      (kind/literal-type? ty) (lit-value st ty)
      ;; a record; {} names no key, so it is any map
      (record-type? ty)
      (record-var-value st facts ty tenv v)
      :else (coll-var-value st facts ty tenv v))))

(defn- any-value
  "A value the solver may choose freely, of any shape: what a lookup into a
  value of unknown shape returns."
  [st]
  (let [facts (atom [])
        v (var-value st facts 'Any {} 'lookup)]
    ;; its type's facts join the definitions, which the formula assumes
    (swap! st update :defs conj-all @facts)
    v))

(defn opaque-first
  "The first of opaque v: some value, or a char or nil of a string's."
  [st v]
  (if (chars? v)
    (let [none (define! st :bool [:= (opaque-count st v) 0])]
      (union-of st [[none {:nil true}]
                    [[:not none] {:const (unknown! st 'first v :int) :ctype :char}]]))
    (unknown-value st 'first v)))

(defn unknown-value
  "What op returns of an opaque v: some value, the same each time op is
  asked of v (Ackermann again)."
  [st op v]
  (let [k [op v]]
    (or (get-in @st [:unknown-values k])
        (let [x (any-value st)] (swap! st assoc-in [:unknown-values k] x) x))))
