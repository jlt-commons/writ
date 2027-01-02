(ns writ.types
  "A minimal type checker over the lowered AST.

  Types come from annotations (`:- T` in w/defn, which expands to a :tag,
  or ^T / ^{:writ/type T} on a plain defn) and from a small inference:
  literals, the core arithmetic, predicate and collection fns, book fn
  signatures and pattern binders (a match hands each binder its field
  type).  Anything else is unknown, and an unknown type never fails a
  check -- except where Bend demands a proof: `+x = v` needs v's type to
  be Data, so a reusable binder must carry or infer one.

  Checked: reusable binders are Data, call arguments against the callee's
  parameter types, the body against the declared return type, and a
  value in call position must be a function."
  (:require [writ.kind :as kind]
            [writ.ann :as ann]
            [writ.lower :as l]
            [writ.pattern :as p]))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(def ^:dynamic *tagged*
  "When true, data values are tagged vectors -- [:Leaf], [:Node l v r] --
  taken apart in plain Clojure: (case (first t) :Leaf .. :Node (let [[_ l
  v r] t] ..)).  The case must name only constructors and cover them all
  (or carry a default), a clause reads only its constructor's fields, and
  a literal [:Ctor ..] carries exactly the fields Ctor declares.
  writ.spec checks plain code with this on."
  false)

(def ^:dynamic *case-states*
  "fn name -> parameter index -> the constructors (symbols) of its data
  type the fn's anns let in, for a fn whose anns step from constructor
  states alone.  writ.spec binds it so an arm no input reaches is told."
  {})

(def data
  "An inferred type known to be Data but otherwise unspecified (a
  collection of Data, a quoted form)."
  :writ/data)

(def infinite
  "An inferred lazy seq with no end: (range), (repeat x), (iterate f x),
  (cycle xs), (repeatedly f), and lazy transforms of one.  Data, but never
  a finite collection."
  :writ/infinite)

(defn- finite-coll? [t tenv]
  (and (some? t)
       (or (= 'String t)
           (and (seq? t) (contains? '#{List Vec Set Map} (first t)))
           (and (symbol? t) (contains? tenv t) (not (:tvar (get tenv t))))
           (and (seq? t) (contains? tenv (first t))))))

(defn plain-type
  "A type with namespaces dropped from its names: writ.kind/Nat is Nat."
  [t]
  (cond
    (symbol? t) (symbol (name t))
    (seq? t) (apply list (map plain-type t))
    (map? t) (update-vals t plain-type)
    :else t))

(defn- known?
  "Is `t` a type writ understands, rather than a host class hint?"
  [t tenv]
  (cond
    (= data t) true
    (kind/literal-type? t) true
    (kind/record-type? t) true
    (symbol? t) (or (contains? kind/base-types t) (contains? tenv t))
    (seq? t) (let [h (first t)]
               (and (symbol? h)
                    (or (= '-> h) (contains? kind/builtin-ctors (name h))
                        (contains? tenv h))))
    :else false))

(defn binder-type
  "The type a binder is annotated with, or nil."
  [b tenv]
  (when (symbol? b)
    (let [m (meta b)
          t (some-> (or (:writ/type m) (:tag m)) plain-type)]
      (when (and t (known? t tenv)) t))))

(defn- data? [t tenv]
  (or (= data t) (= infinite t) (and (some? t) (= kind/kind-Data (kind/type-kind t tenv)))))

(defn- show [t]
  (cond (= data t) "data"
        (= infinite t) "an infinite seq"
        (kind/record-type? t) (str "{" (clojure.string/join ", " (for [[k v] (sort-by (comp str key) t)]
                                                                 (str k " " (show v))))
                                   "}")
        :else (pr-str t)))

(declare compat?)

(defn record-gaps
  "Why a value of record type `act` cannot stand where record `exp` is
  expected: the keys it leaves out, and the keys whose values do not fit,
  as {:missing [k] :wrong [[k exp act]]}; nil when it can.  An (Opt T)
  key may be left out."
  [exp act tenv]
  (let [missing (vec (for [[k t] (sort-by (comp str key) exp)
                           :when (and (not (contains? act k)) (not (kind/opt-type? t)))]
                       k))
        wrong (vec (for [[k t] (sort-by (comp str key) exp)
                         :when (and (contains? act k) (not (compat? t (get act k) tenv)))]
                     [k t (get act k)]))]
    (when (or (seq missing) (seq wrong)) {:missing missing :wrong wrong})))

(defn- passes?
  "The cases where any act may stand for exp: either is a type variable
  or bare data, they are equal, or exp is a type writ does not know."
  [exp act tenv]
  (or (:tvar (get tenv exp)) (:tvar (get tenv act))
      (= data exp) (= data act)
      (= exp act)
      (not (known? exp tenv))
      (contains? '#{Any Any!} exp)
      ;; Any is also what inference writes for a return it could not work
      ;; out (a local fn's), so as an actual it is unknown, and unknowns pass
      (= 'Any act)))

(def ^:private finite-float-types '#{Float Double})
(def ^:private bang-float-types '#{Float! Double!})
(def ^:private float-types '#{Float Double Float! Double!})
(def ^:private numeric-types '#{Nat Int Float Double Float! Double!})

(defn- widens?
  "Nat widens to Int, a String is a finite seq of chars, finite Float/Double
  widen to each other and to Float!/Double! (never from ! back to finite),
  and function types are not compared."
  [exp act]
  (or (and (= 'Int exp) (= 'Nat act))
      (and (= '(List Char) exp) (= 'String act))
      (and (contains? finite-float-types exp) (contains? finite-float-types act))
      (and (contains? bang-float-types exp) (contains? float-types act))
      (and (kind/function-type? exp) (kind/function-type? act))))

(defn- empty-map-compat?
  "Whether a record with every key dissociated, a map of no keys, fits exp."
  [exp act tenv]
  (or (and (kind/record-type? exp) (nil? (record-gaps exp act tenv)))
      (and (seq? exp) (= 'Map (first exp)))
      (and (kind/opt-type? exp) (compat? (second exp) act tenv))))

(defn- opt-compat? [exp act tenv]
  (or (= 'Unit act)
      (if (kind/opt-type? act)
        (compat? (second exp) (second act) tenv)
        (compat? (second exp) act tenv))))

(defn- or-type? [t] (and (seq? t) (= 'Or (first t))))

(defn- members
  "The types an (Or ...) is one of; any other type, itself."
  [t]
  (if (or-type? t) (mapcat members (rest t)) [t]))

(defn- literal-compat?
  "compat? where exp or act is a literal or an (Or ...): a literal fits
  only itself, and where its base type is expected; a value of a literal's
  base type may be any of its values, so it fits, as an unknown does; an
  (Or ...) value fits when each of its types does, and fits an (Or ...)
  when one of the types takes it."
  [exp act tenv]
  (cond
    (or-type? act) (every? #(compat? exp % tenv) (members act))
    (or-type? exp) (boolean (some #(compat? % act tenv) (members exp)))
    (kind/literal-type? exp) (if (kind/literal-type? act)
                               (= exp act)
                               (compat? (kind/literal-base exp) act tenv))
    :else (compat? exp (kind/literal-base act) tenv)))

(defn- same-shape? [exp act]
  (and (seq? exp) (seq? act) (= (first exp) (first act))
       (= (count exp) (count act))))

(declare compat?)

(defn- applied-compat?
  "compat? for an expected type applied to others, (Map K V) or (List T)."
  [exp act tenv]
  (cond
    ;; a record is a map of keywords to its keys' values
    (and (= 'Map (first exp)) (kind/record-type? act))
    (and (compat? (second exp) 'Keyword tenv) (every? #(compat? (nth exp 2) % tenv) (vals act)))
    ;; a (List T) is any seq, a vector among them, as it is at run time
    (and (= 'List (first exp)) (seq? act) (= 'Vec (first act)))
    (compat? (second exp) (second act) tenv)
    (same-shape? exp act)
    (every? true? (map #(compat? %1 %2 tenv) (rest exp) (rest act)))
    :else false))

(defn compat?
  "May a value of type `act` stand where `exp` is expected?  Unknowns
  pass; Nat widens to Int and Float/Double to each other.  A record fits one
  that asks for no more keys; nil fits an (Opt T), and so does a T."
  [exp act tenv]
  (cond
    (or (nil? exp) (nil? act)) true
    ;; a lazy seq with no end is not a finite collection
    (= infinite act) (not (finite-coll? exp tenv))
    (passes? exp act tenv) true
    (some #(or (or-type? %) (kind/literal-type? %)) [exp act]) (literal-compat? exp act tenv)
    (= {} act) (empty-map-compat? exp act tenv)
    (kind/opt-type? exp) (opt-compat? exp act tenv)
    (kind/record-type? exp) (and (kind/record-type? act) (nil? (record-gaps exp act tenv)))
    (widens? exp act) true
    (seq? exp) (applied-compat? exp act tenv)
    :else false))

(defn- nonfinite-operand?
  "Whether an operand type may carry a non-finite float: Any admits ##Inf/##-Inf
  and nan-types also admit ##NaN; recurses through Opt and Or."
  [t]
  (cond
    (kind/nan-type? t) true
    (symbol? t) (= 'Any (symbol (name t)))
    (and (seq? t) (symbol? (first t)) (contains? '#{Opt Or} (symbol (name (first t)))))
    (boolean (some nonfinite-operand? (rest t)))
    :else false))

(defn- widen-literal
  "A literal as its base type; an (Or ...) of literals as theirs, when
  they share one, else Any! if any member may be NaN, Any if any member
  may carry a non-finite float, else data."
  [t]
  (cond
    (kind/literal-type? t) (kind/literal-base t)
    (or-type? t) (let [bs (distinct (map widen-literal (members t)))]
                   (cond
                     (not (next bs)) (first bs)
                     (some kind/nan-type? bs) 'Any!
                     (some nonfinite-operand? bs) 'Any
                     :else data))
    :else t))

(defn- unknown-type? [t]
  (or (nil? t) (= data t) (= infinite t) (= 'Any t)))

(defn- subst-type
  "Type t with each type variable bound in m, {var [type arg-index]},
  put in at once."
  [t m]
  (cond (symbol? t) (if-let [[u] (get m t)] u t)
        (seq? t) (apply list (map #(subst-type % m) t))
        (map? t) (update-vals t #(subst-type % m))
        :else t))

(defn- numeric-union
  "Combine optional integer and float parts into a single type or (Or I F)."
  [int-ty float-ty]
  (cond
    (and int-ty float-ty) (list 'Or int-ty float-ty)
    float-ty float-ty
    int-ty int-ty
    :else data))

(defn- normalize-numeric-member
  "Normalize literal members (integer literals via kind/literal-base, and
  any float literal if present) before numeric classification."
  [t]
  (cond
    (kind/literal-type? t) (kind/literal-base t)
    (or (double? t) (float? t)) (if (Double/isFinite t) 'Double 'Double!)
    :else t))

(defn- numeric-members [ts]
  (map normalize-numeric-member (mapcat members ts)))

(defn- join-numeric
  "Least upper bound of numeric types (including (Or ...) of them),
  preserving mixed integer/float choices and keeping Float!/Double!
  distinct from finite Float/Double. Returns nil if any member is not
  a known numeric type."
  [ts]
  (let [ms (numeric-members ts)]
    (when (and (seq ts) (seq ms) (every? #(contains? numeric-types %) ms))
      (let [int-ty (cond (some #(= 'Int %) ms) 'Int
                         (some #(= 'Nat %) ms) 'Nat
                         :else nil)
            flt-ty (cond (some #(contains? bang-float-types %) ms) 'Double!
                         (some #(contains? finite-float-types %) ms) 'Double
                         :else nil)]
        (numeric-union int-ty flt-ty)))))

(defn- join [a b tenv]
  (let [nj (when (and (some? a) (some? b)) (join-numeric [a b]))]
    (cond
      (= a b) a
      ;; branches of literals, or of choices of them: each one they may be
      (and (some? a) (some? b) (every? kind/literal-type? (concat (members a) (members b))))
      (let [ms (distinct (concat (members a) (members b)))]
        (if (next ms) (apply list 'Or ms) (first ms)))
      nj nj
      ;; a literal beside another type is a value of its base type
      (some #(or (or-type? %) (kind/literal-type? %)) [a b])
      (join (widen-literal a) (widen-literal b) tenv)
      (or (kind/nan-type? a) (kind/nan-type? b)) 'Any!
      (and (data? a tenv) (data? b tenv)) data
      (or (nonfinite-operand? a) (nonfinite-operand? b)) 'Any
      :else nil)))

;; --- core fns ------------------------------------------------------------

(def ^:private numeric-nat
  "Arithmetic that stays in Nat when every argument is Nat."
  '#{inc + * quot rem mod max min})

(def ^:private numeric
  (into numeric-nat '#{dec - abs}))

(def ^:private predicates
  '#{zero? pos? neg? even? odd? = not= < > <= >= == not empty? nil? some?
     contains? true? false? number? integer? int? nat-int? pos-int? neg-int?
     string? keyword? symbol? map? vector? set? seq? coll? fn? boolean?
     identical? every? not-every? not-any? distinct? sequential?})

(def ^:private collection-builders
  '#{vector list hash-map hash-set array-map sorted-map conj assoc dissoc
     disj cons concat into merge vec set reverse sort take drop keys vals
     butlast subvec distinct list*})

(def ^:private element-readers '#{first second last peek nth get})

(def ^:private lazy-transforms
  "Core fns whose result is infinite when a collection argument is."
  '#{map mapcat filter remove keep map-indexed keep-indexed rest next drop
     drop-while take-while take-nth seq concat interleave distinct dedupe
     partition partition-all reductions})

(defn- infinite-ret?
  "Whether core fn f called on args of these types gives an endless seq."
  [f args]
  (or (and (= 'range f) (empty? args))
      (and (= 'repeat f) (= 1 (count args)))
      (and (= 'repeatedly f) (= 1 (count args)))
      (contains? '#{iterate cycle} f)
      (and (contains? lazy-transforms f) (some #(= infinite %) args))))

(defn- definite-float? [t]
  (let [ms (numeric-members [t])]
    (and (seq ms) (every? #(contains? float-types %) ms))))

(defn- mixed-arith-ret [f args ms]
  (let [int-ty (if (or (and (= 'abs f) (= 1 (count args)))
                       (and (contains? numeric-nat f) (not-any? #(= 'Int %) ms)))
                 'Nat
                 'Int)
        flt-ty (cond
                 (some #(contains? bang-float-types %) ms) 'Double!
                 (some #(contains? finite-float-types %) ms) 'Double
                 :else nil)]
    (numeric-union int-ty flt-ty)))

(defn- numeric-ret [f args]
  (if (contains? '#{max min} f)
    (or (join-numeric args)
        (if (some nonfinite-operand? (numeric-members args)) 'Any! data))
    (let [ms (numeric-members args)]
      (cond
        (some definite-float? args)
        (if (some nonfinite-operand? ms) 'Double! 'Double)
        (empty? args) 'Int
        (and (seq ms) (every? #(contains? numeric-types %) ms)) (mixed-arith-ret f args ms)
        (some nonfinite-operand? ms) 'Any!
        ;; a number either way (or a throw): Data, width unknown
        :else data))))

(defn- div-ret [args]
  (let [ms (numeric-members args)]
    (cond
      (some definite-float? args)
      (if (some nonfinite-operand? ms) 'Double! 'Double)
      (some nonfinite-operand? ms) 'Any!
      :else data)))

(defn- const-div-step [a b]
  (if (or (double? a) (float? a) (double? b) (float? b))
    (/ (double a) (double b))
    (/ a b)))

(defn- const-div
  ([a] (if (or (double? a) (float? a)) (/ 1.0 (double a)) (/ a)))
  ([a b] (const-div-step a b))
  ([a b & more] (reduce const-div-step (const-div-step a b) more)))

(def ^:private const-float-ops
  {'+ + '- - '* * '/ const-div 'inc inc 'dec dec 'abs abs
   'quot quot 'rem rem 'mod mod 'max max 'min min})

(defn- unshadowed-core-sym? [ctx env s]
  (and (symbol? s)
       (not (contains? env s))
       (not (get (:sigs ctx) s))
       (or (and (nil? (namespace s)) (not (contains? (:shadow ctx) s)))
           (= "clojure.core" (namespace s)))))

(defn- const-op [ctx env ast]
  (let [f (:fn ast)]
    (when (and (map? f) (= :ref (:op f)) (unshadowed-core-sym? ctx env (:name f)))
      (get const-float-ops (symbol (name (:name f)))))))

(defn- eval-const-op [op operands]
  (try (let [v (apply op operands)]
         (when (number? v) v))
       (catch Exception _ nil)))

(defn- const-num-val
  "Evaluate a constant core numeric AST expression to its numeric value,
  or nil when any subexpression is non-constant, shadowed, or throws."
  [ctx env ast]
  (case (:op ast)
    :lit (when (number? (:val ast)) (:val ast))
    :invoke (when-let [op (const-op ctx env ast)]
              (when-let [operands (reduce (fn [acc a]
                                            (if-some [v (const-num-val ctx env a)]
                                              (conj acc v)
                                              (reduced nil)))
                                          [] (:args ast))]
                (eval-const-op op operands)))
    nil))

(defn- const-float-ret
  "When a core arithmetic expression evaluates over constants to a non-finite
  float (e.g. (* (+ 1.0e308 0.0) 2.0) -> ##Inf, (/ 1.0 (- 1.0 1.0)) -> ##Inf),
  infer Double!. Finite results return nil so core-ret runs normally."
  [ctx env ast]
  (let [v (const-num-val ctx env ast)]
    (when (and (or (double? v) (float? v)) (not (Double/isFinite v)))
      'Double!)))

(defn- seq-ret [args tenv]
  (let [c (first args)]
    (cond
      (and (seq? c) (contains? '#{List Vec} (first c))) (list 'List (second c))
      (= 'String c) '(List Char)
      :else
      (when (every? #(data? % tenv) args) data))))

(defn- collection-ret
  "What a core fn that builds, walks or reads a collection returns."
  [f args tenv]
  (cond
    (= 'range f) data
    (contains? collection-builders f)
    (when (every? #(data? % tenv) args) data)
    (contains? '#{seq rest next} f) (seq-ret args tenv)
    (contains? element-readers f)
    (let [c (first args)]
      (when (and (seq? c) (= 'List (first c))) (second c)))
    :else nil))

(defn- core-ret [f args tenv]
  (cond
    (infinite-ret? f args) infinite
    (and (= 'take f) (some #(= infinite %) args)) data
    (= '/ f) (div-ret args)
    (contains? numeric f) (numeric-ret f args)
    (contains? predicates f) 'Bool
    (= 'count f) 'Nat
    (contains? '#{str subs pr-str} f) 'String
    (= 'keyword f) 'Keyword
    :else (collection-ret f args tenv)))

;; --- the walk ------------------------------------------------------------

(defn- temp? [b]
  (or (:writ/temp (meta b))
      (and (symbol? b) (re-find #"(?:^G__\d+|__auto)(?:__\d+)?$" (name b)))))

(defn- display [s]
  (if (symbol? s) (symbol (clojure.string/replace (name s) #"__\d+$" "")) s))

(defn lit-type [v]
  (cond
    (integer? v) (if (neg? v) 'Int 'Nat)
    (or (double? v) (float? v)) (if (Double/isFinite v) 'Double 'Double!)
    (string? v) 'String
    (char? v) 'Char
    (boolean? v) 'Bool
    ;; a keyword is its own type, so a misspelled one is told apart
    (keyword? v) v
    (symbol? v) 'Symbol
    (nil? v) 'Unit
    (coll? v) data
    :else nil))

(def ^:private seq-readers
  "Core fns that read a value's runtime encoding by position."
  '#{first second last nth nthnext nthrest rest next seq peek get ffirst
     fnext nnext subvec count})

(def ^:private not-callable '#{Nat Int Bool String Char Float Double Float! Double! Unit})

(defn- check-reusable! [nm b t tenv]
  (when (and (= :w (ann/quantity-of b)) (not (temp? b)))
    (cond
      (nil? t)
      (fail! "`" (display b) "` in `" nm "` is reusable (^:many) but its value has "
             "no type writ can infer; annotate it with a Data type (^Nat, or "
             "`:- Nat` in w/defn)")
      (not (data? t tenv))
      (fail! "`" (display b) "` in `" nm "` is reusable (^:many) but its type "
             (show t) " is not Data; a function type cannot be reused"))))

(defn- int-lit [a]
  (when (and (map? a) (= :lit (:op a)) (int? (:val a))) (:val a)))

(defn- at-least
  "The fact that expression `e` is at least `m`, as {e m}; nothing when
  `m` says nothing a Nat does not already know."
  [e m]
  (if (and (map? e) (pos? m)) {e m} {}))

(declare guard-bounds)

(defn- junction-bounds
  "The bounds of an `and` or `or`, which expand to (let [g x] (if g more
  g)) and (let [g x] (if g g more)); nil for any other test."
  [test]
  (let [[g x body] (when (and (= :let (:op test)) (= 1 (count (:bindings test))))
                     (let [[[g x]] (:bindings test)] [g x (:body test)]))
        g-ref? (fn [e] (and (map? e) (= :ref (:op e)) (= g (:name e))))]
    (when (and g (= :if (:op body)) (g-ref? (:test body)))
      (cond
        (g-ref? (:else body))
        [(merge-with max (first (guard-bounds x)) (first (guard-bounds (:then body)))) {}]

        (g-ref? (:then body))
        [{} (merge-with max (second (guard-bounds x)) (second (guard-bounds (:else body))))]

        :else nil))))

(defn- unary-bounds [head a]
  (case head
    zero? [{} (at-least a 1)]
    pos? [(at-least a 1) {}]
    not (let [[t e] (guard-bounds a)] [e t])
    [{} {}]))

(defn- comparison-bounds
  "The bounds a comparison with an integer literal on either side proves."
  [head a b]
  (let [ka (int-lit a)
        kb (int-lit b)
        none [{} {}]]
    (case head
      (= ==) (cond (= 0 kb) [{} (at-least a 1)]
                   (= 0 ka) [{} (at-least b 1)]
                   :else none)
      < (cond kb [{} (at-least a kb)]
              ka [(at-least b (inc ka)) {}]
              :else none)
      > (cond kb [(at-least a (inc kb)) {}]
              ka [{} (at-least b ka)]
              :else none)
      <= (cond kb [{} (at-least a (inc kb))]
               ka [(at-least b ka) {}]
               :else none)
      >= (cond kb [(at-least a kb) {}]
               ka [{} (at-least b (inc ka))]
               :else none)
      none)))

(defn- guard-bounds
  "Lower bounds a test proves: [then-branch else-branch], each {expr n},
  meaning expr >= n there.  (zero? x) and (= x 0) prove x >= 1 in the else
  branch, (pos? x) in the then branch, and a comparison with an integer
  literal proves the bound it implies on the branch where it does; `not`
  swaps them."
  [test]
  (let [head (when (and (= :invoke (:op test)) (= :ref (:op (:fn test))))
               (symbol (name (:name (:fn test)))))
        [a b] (:args test)]
    (or (junction-bounds test)
        (if (not= 2 (count (:args test)))
          (unary-bounds head a)
          (comparison-bounds head a b)))))

(defn- lower-bound
  "What the guards in scope prove `e` is at least: its own bound, or one
  worked out through a dec, an inc or a literal subtraction."
  [env e]
  (let [own (get (::lb env) e)
        h (when (and (= :invoke (:op e)) (= :ref (:op (:fn e))))
            (symbol (name (:name (:fn e)))))
        [a b] (:args e)
        derived (case h
                  dec (some-> (lower-bound env a) dec)
                  inc (some-> (lower-bound env a) inc)
                  - (when-let [k (int-lit b)] (some-> (lower-bound env a) (- k)))
                  (int-lit e))]
    (cond (and own derived) (max own derived)
          :else (or own derived (int-lit e)))))

;; --- tagged data (*tagged*) --------------------------------------------------

(defn- data-type-of
  "[type-name args] when `t` names a declared datatype."
  [t tenv]
  (cond
    (and (symbol? t) (contains? tenv t) (not (:tvar (get tenv t)))) [t []]
    (and (seq? t) (contains? tenv (first t))) [(first t) (vec (rest t))]
    :else nil))

(defn- ctor-fields
  "Constructor `c`'s field types with its type's parameters instantiated."
  [tenv tname args c]
  (let [d (get tenv tname)
        m (zipmap (:params d) args)
        sub (fn sub [x] (cond (symbol? x) (get m x x)
                              (seq? x) (apply list (map sub x))
                              :else x))]
    (mapv sub (:fields (get (:ctors d) c)))))

(defn- ctor-owners
  "The declared types that have constructor `c`: two types may share a
  constructor's name, an expression's :add and an instruction's."
  [tenv c]
  (vec (sort-by str (keep (fn [[tn d]] (when (and (map? d) (contains? (:ctors d) c)) tn)) tenv))))

(defn- ctor-list [tenv tname]
  (sort-by str (keys (:ctors (get tenv tname)))))

(defn- tag-scrut
  "The ref `x` when a case scrutinee is (first x), else nil."
  [scrut]
  (when (and (= :invoke (:op scrut))
             (= :ref (:op (:fn scrut)))
             (= 'first (symbol (name (:name (:fn scrut)))))
             (contains? #{nil "clojure.core"} (namespace (:name (:fn scrut))))
             (= 1 (count (:args scrut)))
             (= :ref (:op (first (:args scrut)))))
    (:name (first (:args scrut)))))

(defn- case-tests [test]
  (if (seq? test) (vec test) [test]))

(declare walk)

;; --- records -------------------------------------------------------------------

(defn- keys-shown [t] (clojure.string/join ", " (map str (sort-by str (keys t)))))

(defn- why-not
  "What keeps a value of type `act` from standing where `exp` is
  expected, when both are records: the keys it leaves out and the keys
  whose values do not fit.  When act is (Opt T) and T would do: that it
  may be nil.  nil otherwise."
  [exp act tenv]
  (cond
    (and (kind/opt-type? act) (not (kind/opt-type? exp)) (compat? exp (second act) tenv))
    (str "it may be nil, as a key that may be absent is; say what to give when it is")
    ;; a literal outside the ones expected: name it
    (some kind/literal-type? (members act))
    (when-let [out (seq (filter #(and (kind/literal-type? %) (not (compat? exp % tenv))) (members act)))]
      (str (clojure.string/join ", " (map show out)) (if (next out) " are" " is")
           " not " (if (kind/literal-type? exp) (show exp) (str "one of " (show exp)))))
    :else
  (when (and (kind/record-type? exp) (kind/record-type? act))
    (when-let [{:keys [missing wrong]} (record-gaps exp act tenv)]
      (clojure.string/join
        "; " (concat (when (seq missing)
                       [(str "the body leaves out " (clojure.string/join ", " (map str missing)))])
                     (for [[k e a] wrong] (str k " is " (show e) ", but the body gives " (show a)))))))))

(defn- record-read
  "The type of reading key k of a value of record type t, which must
  have k: an open map may hold more keys, but a read of one the type
  does not name is most often a misspelt one.  An (Opt T) key reads as
  (Opt T) with a default too: the default is for an absent key, and the
  key may be there, holding nil."
  [ctx t k arg default]
  (let [src (if (= :ref (:op arg)) (str "`" (display (:name arg)) "`") "the value")]
    (when-not (contains? t k)
      (fail! "`" (:nm ctx) "`: " src " is a record with keys " (keys-shown t) ", and has no key " k
             ". Read one of its keys, or add " k " to its type, as (Opt T) if it may be absent"))
    (let [ft (get t k)]
      (cond (nil? default) ft
            (and (kind/opt-type? ft) (compat? (second ft) default (:tenv ctx))) ft
            :else (join ft default (:tenv ctx))))))

(defn- record-update
  "The type of an assoc or dissoc of literal keyword keys on a record:
  the record with those keys set to their values' types, or gone."
  [f t args ats]
  (let [lit-kw? #(and (= :lit (:op %)) (keyword? (:val %)))]
    (case f
      assoc (when (and (odd? (count args)) (every? lit-kw? (take-nth 2 (rest args))))
              (reduce (fn [r [k vt]] (assoc r (:val k) (or vt 'Any)))
                      t (map vector (take-nth 2 (rest args)) (take-nth 2 (drop 2 ats)))))
      dissoc (when (every? lit-kw? (rest args))
               (apply dissoc t (map :val (rest args))))
      nil)))

(defn- destructured
  "The value a map destructure takes apart: its expansion tests
  (seq? x) and, when x is not a seq, is x itself.  The ref x, or nil."
  [init]
  (let [t (:test init)]
    (when (and (= :if (:op init)) (= :invoke (:op t))
               (= :ref (:op (:fn t))) (= 'seq? (symbol (name (:name (:fn t)))))
               (= 1 (count (:args t))) (= :ref (:op (first (:args t))))
               (= (first (:args t)) (:else init)))
      (:name (:else init)))))

(defn- built-type
  "The type of a literal [:Ctor field ...].  Its field count must match,
  and each field whose type is known must fit: a type parameter is
  instantiated by the first field that is exactly that parameter, widened
  when a later field's type is wider (Double then Double! is Double!), and
  must agree everywhere after.  Only a provable mismatch fails; unknown
  types pass.  The value is typed (T args) when every parameter was
  instantiated, else as some data."
  [ctx owner k ts]
  (let [{:keys [nm tenv]} ctx
        d (get tenv owner)
        fs (:fields (get (:ctors d) k))
        params (set (:params d))]
    (when (not= (count ts) (count fs))
      (fail! "`" nm "`: " k " takes " (count fs) " field(s) but is built with " (count ts)))
    (let [inst (reduce
                 (fn [m [i f t]]
                   (if (contains? params f)
                     (let [[prev from] (get m f)]
                       (cond
                         (unknown-type? t) m
                         (nil? prev) (assoc m f [t (inc i)])
                         (compat? prev t tenv) m
                         (compat? t prev tenv) (assoc m f [t (inc i)])
                         :else
                         (fail! "`" nm "`: field " (inc i) " of " k " expects " f
                                ", which field " from " made " (show prev)
                                ", but is given " (show t))))
                     m))
                 {} (map vector (range) fs ts))
          sub (fn sub [x] (cond (symbol? x) (if-let [[t] (get inst x)] t x)
                                (seq? x) (apply list (map sub x))
                                :else x))
          ;; an uninstantiated parameter stands for any type
          tenv* (into tenv (map (fn [p] [p {:arity 0 :params [] :ctors {} :tvar true}]))
                      (remove inst params))]
      (doseq [[i f t] (map vector (range) fs ts)]
        (let [ft (sub f)]
          (when-not (compat? ft t tenv*)
            (fail! "`" nm "`: field " (inc i) " of " k " expects " (show ft)
                   " but is given " (show t)))))
      (cond
        (empty? params) owner
        (every? inst (:params d)) (apply list owner (map #(first (get inst %)) (:params d)))
        :else data))))

(defn- check-dead-arms!
  "Fail on a case arm no input reaches: one for a constructor no ann of
  the fn lets in, when a default takes the rest, and a default when every
  constructor has its own arm."
  [{:keys [nm case-states]} x src seen default? missing]
  (let [allowed (get case-states (display x))]
    (when (and allowed default?)
      (when-let [dead (first (sort (remove allowed seen)))]
        (fail! "`" nm "`: in the `case` on `" src "`, the arm for :" dead " is never taken: no ann of `"
               nm "` lets a " dead " in; drop the arm, and the default takes what is left")))
    (when (and default? (empty? missing))
      (fail! "`" nm "`: the `case` on `" src "` has an arm for every constructor, so its default is"
             " never taken; drop it"))))

(defn- walk-tag-case
  "(case (first x) :Ctor body ...) over a tagged data value."
  [ctx env ast x t]
  (let [{:keys [nm tenv]} ctx
        [tname _] (data-type-of t tenv)
        ctors (ctor-list tenv tname)
        shown (str "(" (clojure.string/join ", " ctors) ")")
        src (display (get (::origin env) x x))
        seen (atom #{})
        bodies (for [{:keys [test body]} (:clauses ast)]
                 (let [ks (case-tests test)
                       cs (mapv (fn [k]
                                  (let [c (when (keyword? k) (symbol (name k)))]
                                    (when-not (and c (contains? (set ctors) c))
                                      (fail! "`" nm "`: " (pr-str k) " is not a constructor of "
                                             tname " " shown))
                                    c))
                                ks)]
                   (swap! seen into cs)
                   ;; a clause of several constructors, (:add :mul), reads
                   ;; a field where all of them agree on its type
                   (walk ctx (if (seq cs)
                               (assoc-in env [::ctor x] {:type t :ctors (vec cs)})
                               env)
                         body)))
        ts (doall bodies)
        missing (remove @seen ctors)]
    (check-dead-arms! ctx x src @seen (some? (:default ast)) missing)
    (when (and (seq missing) (nil? (:default ast)))
      (fail! "`" nm "`: the `case` on `" src "` (" (show t) ") does not handle "
             (clojure.string/join ", " (map #(str ":" %) missing))
             "; add a clause for it, or a default"))
    (reduce (fn [acc b] (join acc b tenv))
            (cond-> (vec ts) (:default ast) (conj (walk ctx env (:default ast)))))))

(defn- tuple-element
  "The type of a positional read of a tuple: `(Tuple A B)` read by first,
  second, or nth at a literal index, which is how destructuring reads it."
  [f t args]
  (when (and (seq? t) (= 'Tuple (first t)))
    (let [i (case f
              first 0
              second 1
              nth (let [a (second args)]
                    (when (and (= :lit (:op a)) (int? (:val a))) (:val a))))
          ts (vec (rest t))]
      (when (and i (< -1 i (count ts)))
        (nth ts i)))))

(defn- tagged-read
  "A positional read of a tagged data value.  Inside a case clause that
  fixed its constructor, (nth x i) reads field i (0 is the tag); anywhere
  else the encoding is off limits."
  [ctx env s a ats]
  (let [{:keys [nm tenv]} ctx
        x (:name a)
        src (display (get (::origin env) x x))
        refined (get-in env [::ctor x])
        f (symbol (name s))
        idx (let [i (second (:args ats))] i)]
    (if (and refined (contains? '#{nth first second} f))
      (let [i (case f first 0 second 1 (:val idx))
            [tname args] (data-type-of (:type refined) tenv)
            fss (map #(ctor-fields tenv tname args %) (:ctors refined))
            at (fn [fs] (when (<= 1 i (count fs)) (nth fs (dec i))))]
        (cond
          (not (integer? i)) nil
          (zero? i) 'Keyword
          (and (every? at fss) (apply = (map at fss))) (at (first fss))
          (every? at fss)
          (fail! "`" nm "`: " (clojure.string/join ", " (:ctors refined)) " differ in the type of field "
                 i " of `" src "`; give each constructor a clause of its own")
          :else (let [[c fs] (first (remove (comp at second) (map vector (:ctors refined) fss)))]
                  (fail! "`" nm "`: " c " has " (count fs) " field(s), but `"
                         src "` is read at position " i "; destructure at most "
                         (inc (count fs)) " element(s), the tag first"))))
      (fail! "`" src "` in `" nm "` has data type " (show (:type refined (get env x)))
             "; take it apart with `(case (first " src ") ...)`, not `" f "`"))))

;; walk dispatches on the node's :op to one fn per kind of node, each
;; taking the walk's ctx (:nm, :tenv, :sigs, :shadow) and the env of
;; local types.

(defn- walk-ref [ctx env ast]
  (or (get env (:name ast))
      (when-let [s (and (not (contains? env (:name ast)))
                        (get (:sigs ctx) (:name ast)))]
        ;; a generic fn's type parameters are open here: any type
        (let [any (zipmap (:forall s) (repeat ['Any]))
              t #(if % (subst-type % any) 'Any)]
          (apply list '-> (concat (map t (:params s)) [(t (:ret s))]))))))

(defn- vec-fits
  "Of the types that share constructor k's name, the ones a literal with
  field types ts fits: its field count, then its fields' types."
  [ctx owners k ts]
  (if (next owners)
    (filterv #(try (built-type ctx % k (rest ts)) true
                   (catch clojure.lang.ExceptionInfo _ false))
             owners)
    owners))

(defn- walk-vec [ctx env ast]
  (let [tenv (:tenv ctx)
        items (:items ast)
        ts (mapv #(walk ctx env %) items)
        k (when (and *tagged* (= :lit (:op (first items))) (keyword? (:val (first items))))
            (symbol (name (:val (first items)))))
        owners (when k (ctor-owners tenv k))
        fits (vec-fits ctx owners k ts)]
    (cond
      (= 1 (count fits)) (built-type ctx (first fits) k (rest ts))
      (seq fits) (fail! "`" (:nm ctx) "`: " (pr-str (vec (cons (:val (first items)) (map (constantly '_) (rest items)))))
                        " could be a value of " (clojure.string/join " or " fits)
                        "; give their constructors different fields, or different names")
      (seq owners) (built-type ctx (first owners) k (rest ts))
      :else (when (every? #(data? % tenv) ts) data))))

(defn- walk-set [ctx env ast]
  (let [ts (mapv #(walk ctx env %) (:items ast))]
    (when (every? #(data? % (:tenv ctx)) ts) data)))

(defn- walk-map [ctx env ast]
  (let [ts (mapv #(walk ctx env %) (concat (:keys ast) (:vals ast)))
        ks (:keys ast)]
    (if (and (seq ks) (every? #(and (= :lit (:op %)) (keyword? (:val %))) ks))
      ;; keyword keys: a record, each key of its value's type
      (zipmap (map :val ks) (map #(or % 'Any) (drop (count ks) ts)))
      (when (every? #(data? % (:tenv ctx)) ts) data))))

(defn- walk-if [ctx env ast]
  (let [[pt pe] (guard-bounds (:test ast))
        pos (fn [e bs] (update e ::lb #(merge-with max % bs)))]
    (walk ctx env (:test ast))
    (join (walk ctx (pos env pt) (:then ast)) (walk ctx (pos env pe) (:else ast)) (:tenv ctx))))

(defn- walk-case [ctx env ast]
  (let [x (and *tagged* (tag-scrut (:scrut ast)))]
    (if (and x (data-type-of (get env x) (:tenv ctx)))
      (walk-tag-case ctx env ast x (get env x))
      (do (walk ctx env (:scrut ast))
          (reduce (fn [acc b] (join acc (walk ctx env b) (:tenv ctx)))
                  (map #(walk ctx env (:body %)) (cond-> (vec (:clauses ast))
                                                   (:default ast) (conj {:body (:default ast)}))))))))

(defn- init-type
  "The type a let binding's init walks to; a map destructure's temp
  takes its source's record type."
  [ctx e init]
  (let [it (walk ctx e init)
        x (destructured init)]
    (if (and x (kind/record-type? (get e x))) (get e x) it)))

(defn- bind-local
  "env with binder b bound to init: its declared type, which the init
  must fit, or else the init's."
  [ctx e [b init]]
  (let [{:keys [nm tenv]} ctx
        it (init-type ctx e init)
        bt (binder-type b tenv)]
    (when (and bt it (not (compat? bt it tenv)))
      (fail! "`" (display b) "` in `" nm "` is declared "
             (show bt) " but bound to " (show it)))
    (let [t (or bt it)
          src (when (= :ref (:op init)) (:name init))]
      (check-reusable! nm b t tenv)
      (cond-> (assoc e b t)
        (:writ/temp (meta b)) (update ::temps (fnil conj #{}) b)
        ;; a destructure temp aliases its source
        (and src (get-in e [::ctor src]))
        (assoc-in [::ctor b] (get-in e [::ctor src]))
        src (assoc-in [::origin b] (get-in e [::origin src] src))))))

(defn- walk-let [ctx env ast]
  (walk ctx (reduce #(bind-local ctx %1 %2) env (:bindings ast)) (:body ast)))

(defn- walk-fn [ctx env ast]
  (let [{:keys [nm tenv]} ctx
        ps (remove nil? (:params ast))
        env* (into (cond-> env (:name ast) (assoc (:name ast) nil))
                   (map (fn [p] [p (binder-type p tenv)])) ps)
        _ (doseq [p ps]
            (when-let [t (:writ/type (meta p))]
              (kind/check-type t tenv #{}))
            (check-reusable! nm p (binder-type p tenv) tenv))
        rt (walk ctx env* (:body ast))]
    (apply list '-> (concat (map #(or (binder-type % tenv) 'Any) ps)
                            [(or rt 'Any)]))))

;; --- invoking a named fn ---------------------------------------------------

(defn- core-fn?
  "Whether s names a clojure.core fn rather than one the book defines."
  [ctx s]
  (and (or (nil? (namespace s)) (= "clojure.core" (namespace s)))
       (not (contains? (:shadow ctx) s))))

(defn- data-type? [t tenv]
  (or (and (contains? tenv t) (not (:tvar (get tenv t))))
      (and (seq? t) (contains? tenv (first t)))))

(defn- uncallable-local? [tenv lt]
  (and lt (or (contains? not-callable lt) (data-type? lt tenv))))

(defn- nat-subtraction?
  "Under guards proving it big enough, dec of a Nat, or a literal
  subtracted from one, stays Nat (Bend's 1n+p arm)."
  [ctx env s ast ats]
  (and (core-fn? ctx s)
       (= 'Nat (first ats))
       (let [[a b] (:args ast)
             k (case (symbol (name s))
                 dec (when (= 1 (count (:args ast))) 1)
                 - (when (= 2 (count (:args ast))) (int-lit b))
                 nil)]
         (and k (<= 0 k) (<= k (or (lower-bound env a) 0))))))

(defn- instantiate
  "Type parameters vs of a generic fn bound by matching each parameter
  type against the type of the argument passed for it, as
  {var [type arg-index]}.  A variable takes the first type that fixes
  it, widened when a later argument's type is wider (Nat then Int is
  Int); an unknown type fixes nothing.  Two types neither of which fits
  the other are a mismatch.  A part of a parameter type with a shape the
  argument's lacks is left to the argument check that follows."
  [s vs pts ats tenv]
  (letfn [(step [i pat act m]
            (cond
              (contains? vs pat)
              (let [[prev from] (get m pat)]
                (cond
                  (unknown-type? act) m
                  (nil? prev) (assoc m pat [act i])
                  (compat? prev act tenv) m
                  (compat? act prev tenv) (assoc m pat [act i])
                  :else (fail! "`" (if (namespace s) s (display s)) "`'s type variable " pat
                               " is " (show prev) " by argument " (inc from) " but "
                               (show act) " by argument " (inc i))))
              (and (seq? pat) (seq? act) (= (first pat) (first act)))
              (or (p/match-parts #(step i %1 %2 %3) (rest pat) (rest act) m) m)
              :else m))]
    (reduce (fn [m [i pt at]] (step i pt at m)) {} (map vector (range) pts ats))))

(defn- signature-call
  "The return type of a call to a book fn, its args checked against its
  parameter types.  A generic fn's type parameters are first instantiated
  from the arguments; one the arguments leave open stands for any type,
  and a return type that names one is unknown."
  [tenv s sig ats]
  (let [{:keys [params ret forall]} sig
        m (if (seq forall) (instantiate s forall params ats tenv) {})
        open (remove m forall)
        tenv* (into tenv (map (fn [v] [v {:arity 0 :params [] :ctors {} :tvar true}])) open)]
    (doseq [[i pt at] (map vector (range) (map #(subst-type % m) params) ats)]
      (when-not (compat? pt at tenv*)
        (fail! "`" (if (namespace s) s (display s)) "` expects " (show pt) " for argument "
               (inc i) " but is passed " (show at)
               (when-let [why (why-not pt at tenv*)] (str ": " why)))))
    (let [r (subst-type ret m)]
      (when-not (some (set open) (tree-seq coll? seq r))
        r))))

(defn- tagged-seq-read? [ctx env s ast ats]
  (and *tagged*
       (contains? seq-readers (symbol (name s)))
       (core-fn? ctx s)
       (let [a (first (:args ast))]
         (and (map? a) (= :ref (:op a))
              (or (get-in env [::ctor (:name a)])
                  (data-type-of (first ats) (:tenv ctx)))))))

(defn- encoding-read?
  "A positional core read of a data value outside the tagged encoding,
  where its encoding is not its interface."
  [ctx env s ast ats]
  (and (contains? seq-readers (symbol (name s)))
       (core-fn? ctx s)
       (let [a (first (:args ast))]
         (and (map? a) (= :ref (:op a))
              (not (contains? (::temps env) (:name a)))
              (data-type? (first ats) (:tenv ctx))))))

(defn- tuple-read [ctx s ast ats]
  (and (contains? '#{first second nth} (symbol (name s)))
       (core-fn? ctx s)
       (tuple-element (symbol (name s)) (first ats) (:args ast))))

(defn- record-op?
  "A record read by get, or changed by assoc or dissoc, on literal keys."
  [ctx s ast ats]
  (and (core-fn? ctx s)
       (kind/record-type? (first ats))
       (contains? '#{get assoc dissoc} (symbol (name s)))
       (or (not= 'get (symbol (name s)))
           (and (<= 2 (count ats) 3) (= :lit (:op (second (:args ast))))
                (keyword? (:val (second (:args ast))))))))

(defn- record-op [ctx s ast ats]
  (if (= 'get (symbol (name s)))
    (record-read ctx (first ats) (:val (second (:args ast))) (first (:args ast)) (nth ats 2 nil))
    (record-update (symbol (name s)) (first ats) (:args ast) ats)))

(defn- walk-named-call [ctx env ast ats]
  (let [{:keys [tenv sigs]} ctx
        s (:name (:fn ast))
        local? (contains? env s)
        lt (get env s)]
    (cond
      (and local? (uncallable-local? tenv lt))
      (fail! "`" (display s) "` has type " (show lt) ", which is not a "
             "function; it cannot be applied")

      local? (when (kind/function-type? lt) (last lt))

      (nat-subtraction? ctx env s ast ats) 'Nat

      (get sigs s) (signature-call tenv s (get sigs s) ats)

      (tagged-seq-read? ctx env s ast ats)
      (tagged-read ctx env s (first (:args ast)) ast)

      (encoding-read? ctx env s ast ats)
      (fail! "`" (display (:name (first (:args ast)))) "` has data type "
             (show (first ats)) "; take it apart with `match`, not `"
             (symbol (name s)) "` (its encoding is not its interface)")

      (tuple-read ctx s ast ats) (tuple-read ctx s ast ats)

      (record-op? ctx s ast ats) (record-op ctx s ast ats)

      (or (and (nil? (namespace s)) (not (contains? (:shadow ctx) s)))
          (= "clojure.core" (namespace s)))
      (let [f (symbol (name s))]
        (or (const-float-ret ctx env ast) (core-ret f ats tenv)))

      :else nil)))

(defn- walk-invoke [ctx env ast]
  (let [f (:fn ast)
        ats (mapv #(walk ctx env %) (:args ast))]
    (cond
      ;; (:k m) and (:k m default): a record's key
      (and (map? f) (= :lit (:op f)) (keyword? (:val f)) (<= 1 (count ats) 2)
           (kind/record-type? (first ats)))
      (record-read ctx (first ats) (:val f) (first (:args ast)) (second ats))

      (not (and (map? f) (= :ref (:op f))))
      (do (walk ctx env f) nil)

      :else (walk-named-call ctx env ast ats))))

(defn- walk [ctx env ast]
  (case (:op ast)
    :lit (lit-type (:val ast))
    :ref (walk-ref ctx env ast)
    :vec (walk-vec ctx env ast)
    :set (walk-set ctx env ast)
    :map (walk-map ctx env ast)
    :do (do (doseq [s (:stmts ast)] (walk ctx env s)) (walk ctx env (:ret ast)))
    :if (walk-if ctx env ast)
    :case (walk-case ctx env ast)
    (:let :loop) (walk-let ctx env ast)
    :fn (walk-fn ctx env ast)
    :recur (do (doseq [a (:args ast)] (walk ctx env a)) nil)
    :invoke (walk-invoke ctx env ast)
    nil))

(defn check-types
  "Run the type checks over a uniquified defn body.  `ctx` carries :tenv
  (declared datatypes), :sigs (book fn name -> {:params [type] :ret type})
  and :shadow (the book's names)."
  [nm params ret body-ast ctx]
  (let [tenv (or (:tenv ctx) {})
        ps (filter symbol? params)
        states (get *case-states* (symbol (name nm)))
        ctx (assoc ctx :nm nm :tenv tenv
                   :case-states (into {} (for [[i p] (map-indexed vector params)
                                               :let [cs (get states i)]
                                               :when (and cs (symbol? p))]
                                           [(display p) cs])))
        env (into {} (map (fn [p] [p (binder-type p tenv)])) ps)]
    (doseq [p ps]
      (when-let [t (:writ/type (meta p))]
        (kind/check-type t tenv #{}))
      (when (and (= :w (ann/quantity-of p)) (nil? (get env p)))
        (fail! "`" p "` in `" nm "` is reusable (^:many) but has no type; "
               "annotate it with a Data type (^Nat on a plain defn, `:- Nat` "
               "in w/defn)"))
      (check-reusable! nm p (get env p) tenv))
    (let [rt (walk ctx env body-ast)
          ret (some-> ret plain-type)]
      (when (and ret (known? ret tenv) (not (compat? ret rt tenv)))
        (fail! "`" nm "` returns " (show ret) " but its body has type " (show rt)
               (when-let [why (why-not ret rt tenv)] (str ": " why)))))))
