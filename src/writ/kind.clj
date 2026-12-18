(ns writ.kind
  "Well-kindedness of the type expressions in annotations.

  A type is well-kinded when every constructor is applied to the arity it was
  declared with (writ.data), every argument is itself a type, and every name is
  a ground type, a declared type, or an in-scope name (a parameter, which in a
  dependent type may legitimately appear inside a type).")

(def base-types
  '#{Nat Bool Unit Int String Char Float Double Keyword Symbol Any
     ;; the same, but with NaN among their values
     Any! Float! Double!})

(def builtin-ctors
  "Built-in type constructors: name -> fixed arity, or :nary for one or more.
  `List`, `Vec` and `Set` take an element type, `Map` a key and a value
  type; `Tuple` and `&` are n-ary products (the latter is a multi-value
  return); `(Opt T)` is a T or nil.  Each is Data when its arguments are.
  A map literal is a record type: {:id Nat, :nick (Opt String)} is a map
  with those keys, each value of its type, and an (Opt T) key may be
  absent."
  {"List" 1 "Vec" 1 "Set" 1 "Map" 2 "Tuple" :nary "&" :nary "Opt" 1 "Or" :nary})

(defn nan-type?
  "May a value of type ty be ##NaN itself: a ! type, or a choice or an
  optional of one?  A NaN is never = to itself, where a collection holding
  one is = to the same object (= meets it first)."
  [ty]
  (cond
    (symbol? ty) (contains? '#{Double! Float! Any!} (symbol (name ty)))
    (and (seq? ty) (symbol? (first ty)) (contains? '#{Opt Or} (symbol (name (first ty))))) (boolean (some nan-type? (rest ty)))
    :else false))

(defn literal-type?
  "Is ty a literal, a type of one value: a keyword, string, integer or
  boolean, as :open in (Or :open :overdrawn)?"
  [ty]
  (or (and (keyword? ty) (not= "writ" (namespace ty))) (string? ty) (integer? ty) (boolean? ty)))

(defn literal-base
  "The base type a literal type's value is of."
  [ty]
  (cond (keyword? ty) 'Keyword
        (string? ty) 'String
        (integer? ty) (if (neg? ty) 'Int 'Nat)
        (boolean? ty) 'Bool))

(defn- builtin-arity [s] (get builtin-ctors (name s)))

(defn- plain [s] (symbol (name s)))
(defn- base? [s] (contains? base-types (plain s)))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn index-type?
  "Is ty an (Index :key Record ...), a map of records keyed by a field?"
  [ty]
  (and (seq? ty) (symbol? (first ty)) (= 'Index (plain (first ty)))))

(defn index-parts
  "{:key :of :unique} of an (Index :key Record :unique [:field ...])."
  [ty]
  (let [[_ k r & opts] ty]
    {:key k :of r :unique (let [u (:unique (apply hash-map opts))] (if (vector? u) u []))}))

(declare check-type record-type?)

(defn- check-index [ty tenv allowed]
  (let [[_ k r & opts] ty
        shape (str "an Index is (Index :key Record), or (Index :key Record :unique [:field ...]), had "
                   (pr-str ty))]
    (when-not (and (keyword? k) (some? r) (even? (count opts))
                   (every? #{:unique} (take-nth 2 opts))
                   (every? vector? (take-nth 2 (rest opts))))
      (fail! shape))
    (check-type r tenv allowed)
    (let [{:keys [unique]} (index-parts ty)]
      (when-not (every? keyword? unique)
        (fail! shape))
      (when (record-type? r)
        (when-not (contains? r k)
          (fail! "`" (pr-str ty) "` keys each record by " k ", which the record does not have"))
        (doseq [u unique :when (not (contains? r u))]
          (fail! "`" (pr-str ty) "`: :unique names " u ", which the record does not have"))))
    true))

(defn- qualified-elsewhere?
  "Is s a symbol qualified by a namespace other than writ's own?"
  [s]
  (and (symbol? s) (namespace s) (not (contains? #{"writ.kind" "writ.core"} (namespace s)))))

(defn- check-type-name [ty tenv allowed]
  (cond
    (base? ty) true
    ;; a declared type shadows a built-in constructor of the same name
    (and (contains? builtin-ctors (name ty)) (not (contains? tenv (plain ty))))
    (let [a (builtin-arity ty)]
      (fail! "`" ty "` is a type constructor; it needs "
             (if (= a :nary) "one or more" a) " type argument(s)"))
    (contains? allowed (plain ty)) true
    (contains? tenv (plain ty))
    (let [a (:arity (get tenv (plain ty)))]
      (if (zero? a)
        true
        (fail! "`" ty "` is a type constructor; it needs " a " type argument(s)")))
    :else (fail! "`" ty "` is not a type")))

(defn- check-record-type [ty tenv allowed]
  (when (empty? ty)
    (fail! "`{}` is not a type; a record names at least one key"))
  (doseq [[k v] ty]
    (when-not (keyword? k)
      (fail! "`" (pr-str ty) "` is not a type; a record's keys are keywords, had `"
             (pr-str k) "`"))
    (check-type v tenv allowed))
  true)

(defn- check-declared-app
  "Check (h args...) where h names a type tenv may declare."
  [ty h tenv allowed]
  (let [info (get tenv (plain h))]
    (cond
      (nil? info) (fail! "`" h "` is not a declared type")
      (not= (:arity info) (count (rest ty)))
      (fail! "`" h "` takes " (:arity info) " type argument(s), got "
             (count (rest ty)))
      :else (do (doseq [a (rest ty)] (check-type a tenv allowed)) true))))

(defn- check-type-app [ty tenv allowed]
  (let [h (first ty)]
    (cond
      (qualified-elsewhere? h)
      (fail! "`" h "` is not a type; a type name is unqualified (or writ.kind/...)")
      (= '-> h) (do (when (empty? (rest ty))
                      (fail! "`(->)` needs at least a result type"))
                    (doseq [a (rest ty)] (check-type a tenv allowed)) true)
      (and (symbol? h) (contains? builtin-ctors (name h))
           (not (contains? tenv (plain h))))
      (let [a (builtin-arity h) n (count (rest ty))]
        (if (or (and (= a :nary) (pos? n)) (= a n))
          (do (doseq [x (rest ty)] (check-type x tenv allowed)) true)
          (fail! "`" h "` takes " (if (= a :nary) "one or more" a) " type argument(s), got " n)))
      (symbol? h) (check-declared-app ty h tenv allowed)
      :else (fail! "`" ty "` is not a type"))))

(defn check-type
  "Check `ty` under `tenv` (name -> {:arity n}) with `allowed` names in scope.
  Returns true or throws."
  [ty tenv allowed]
  (cond
    (and (index-type? ty) (not (contains? tenv 'Index)))
    (check-index ty tenv allowed)

    (qualified-elsewhere? ty)
    (fail! "`" ty "` is not a type; a type name is unqualified (or writ.kind/...)")

    (literal-type? ty) true
    (symbol? ty) (check-type-name ty tenv allowed)
    (map? ty) (check-record-type ty tenv allowed)
    (seq? ty) (check-type-app ty tenv allowed)
    :else (fail! "`" ty "` is not a type")))

;; --- kinds ---------------------------------------------------------------

(def kind-Type :Type)
(def kind-Data :Data)

(defn record-type?
  "Is ty a record type, a map of keyword keys to their types?"
  [ty]
  (and (map? ty) (seq ty) (every? keyword? (keys ty))))

(defn opt-type?
  "Is ty (Opt T), a T or nil?"
  [ty]
  (and (seq? ty) (symbol? (first ty)) (= 'Opt (plain (first ty))) (= 2 (count ty))))

(defn function-type?
  "Is `ty` a function type `(-> A B ...)`?"
  [ty]
  (and (seq? ty) (symbol? (first ty)) (= '-> (plain (first ty)))))

(defn- subst-param
  "Substitute a declaration's type parameters into a field type."
  [ty sub]
  (cond
    (symbol? ty) (get sub (plain ty) ty)
    ;; rebuild as a list: a vector would no longer read as a type form
    (seq? ty) (with-meta (apply list (map #(subst-param % sub) ty)) (meta ty))
    :else ty))

(declare kind-of)

(defn- ctor-kind [info seen tenv]
  (if (some (fn [f] (= kind-Type (kind-of f seen tenv)))
            (mapcat :fields (vals (:ctors info))))
    kind-Type
    kind-Data))

(defn- name-kind [t seen tenv]
  (let [nm (plain t)
        info (get tenv nm)]
    (cond
      ;; a type variable is Data only when declared so
      (:tvar info) (if (:data info) kind-Data kind-Type)
      ;; only a declared ground type is provably Data; Any, a
      ;; type parameter or a parameter used as a type is opaque
      ;; (Bend: an opaque T: Type never licenses +)
      (nil? info) (if (and (base? t) (not= 'Any (plain t)))
                    kind-Data
                    kind-Type)
      (pos? (:arity info)) kind-Type
      ;; cycle through a recursive datatype: innocent on this
      ;; path; a fn field elsewhere is still visited separately
      (contains? seen nm) kind-Data
      :else (ctor-kind info (conj seen nm) tenv))))

(defn- declared-app-kind
  "Kind of (h args...) for a declared datatype h: its constructors' kinds
  with the arguments put for its parameters."
  [t info seen tenv]
  (let [h (first t)
        args (rest t)
        sub (zipmap (map plain (:params info)) args)]
    (if (not= (:arity info) (count args))
      kind-Type
      (ctor-kind (update info :ctors
                         (fn [cs] (into {}
                                        (map (fn [[cn c]]
                                               [cn (update c :fields
                                                           (fn [fs] (mapv #(subst-param % sub) fs)))]))
                                        cs)))
                 (conj seen (plain h))
                 tenv))))

(defn- app-kind [t seen tenv]
  (let [h (first t)]
    (cond
      (and (symbol? h) (contains? builtin-ctors (name h))
           (not (contains? tenv (plain h))))
      (if (some #(= kind-Type (kind-of % seen tenv)) (rest t)) kind-Type kind-Data)
      (symbol? h)
      (let [info (get tenv (plain h))]
        (cond
          (nil? info) kind-Type
          (contains? seen (plain h)) kind-Data
          :else (declared-app-kind t info seen tenv)))
      :else kind-Type)))

(defn- kind-of [t seen tenv]
  (cond
    (function-type? t) kind-Type
    ;; what inference knows only to be data
    (= :writ/data t) kind-Data
    (literal-type? t) kind-Data
    (and (index-type? t) (not (contains? tenv 'Index))) (kind-of (:of (index-parts t)) seen tenv)
    (map? t) (if (some #(= kind-Type (kind-of % seen tenv)) (vals t)) kind-Type kind-Data)
    (symbol? t) (name-kind t seen tenv)
    (seq? t) (app-kind t seen tenv)
    :else kind-Type))

(defn type-kind
  "Kind of a type expression, either :Data or :Type.

  A function type is :Type.  A ground type and a datatype are :Data.  A
  datatype that stores a function anywhere is :Type: directly in a field,
  through a type parameter (`(Box (-> Nat Nat))` -- a parameter carries the
  kind of what instantiates it), or nested in another datatype.  A bare type
  constructor (`Box` with its argument missing) is :Type."
  [ty tenv]
  (kind-of ty #{} tenv))

(defn check-binder-kind
  "A reusable (`^:many`) binder needs a type of kind :Data.  A function type is
  never :Data, so a function-typed binder cannot be reused."
  [nm p tenv]
  (let [reusable? (= :w (:q p))
        pname (:name p)
        ty (:type p)]
    (when (and reusable? (some? ty) (not= kind-Data (type-kind ty tenv)))
      (fail! "`" pname "` in `" nm "` is reusable (^:many) but its type is not "
             "Data; a function type cannot be reused"))))
