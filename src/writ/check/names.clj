(ns writ.check.names
  "Lexical-scope-aware namespace normalization for writ.check.

  Resolves qualified symbols the way the book's ns (or current ns) would:
  a name qualified with the book's own ns or an alias of it becomes an
  unqualified book-local name unless an enclosing lexical binder shadows
  that simple name, in which case it stays qualified with the book's
  canonical ns so it continues to denote the top-level global rather than
  the shadowing local."
  (:require [writ.check.ast :refer [fail! qname-of walk-ast named-fns]]
            [writ.lower :as l]))

(def core-names
  "Names resolvable in clojure.core; invoking them is always in scope."
  (into #{} (map key) (ns-publics 'clojure.core)))

(def core-arities
  "name -> {:min :max} for non-macro clojure.core publics, derived from the
  host's own :arglists at load time (typedclojure checks core call arity
  from its annotations of clojure.core; writ's port reads the host's own
  declarations instead of keeping a hand-rolled table).  A nil :max means
  some arglist is variadic."
  (into {}
        (keep (fn [[k v]]
                (let [m (meta v)]
                  (when (and (:arglists m) (not (:macro m)))
                    (let [forms (map (fn [al]
                                       (let [ri (first (keep-indexed
                                                        (fn [i s] (when (= '& s) i))
                                                        al))]
                                         [(if ri ri (count al)) (boolean ri)]))
                                     (:arglists m))]
                      [(symbol (name k))
                       {:min (apply min (map first forms))
                        :max (when-not (some second forms)
                               (apply max (map first forms)))}])))))
        (ns-publics 'clojure.core)))

(def ^:private nested-def-heads
  "Heads that bind a top-level name. Inside a body they would escape the
  book: a book is never evaluated, so there is no var to create and the
  name would slip past every rule (order, quantity, termination)."
  #{"def" "defn" "defn-" "declare" "defonce" "defmulti" "defmethod" "defmacro"
    "defprotocol" "defrecord" "deftype" "defstruct" "definline" "definterface"})

(def pair-tails
  "Core fns whose variadic tail is key/value pairs, ported from typedclojure's
  clojure.core annotations, which type the tail as `(t/cat k v) :*`: name
  -> the fixed arguments before the pairs.  Both hosts throw on an odd
  tail."
  '{hash-map 0, array-map 0, sorted-map 0, sorted-map-by 1, assoc 1})

(defn own-ns-ref?
  "Whether symbol `s` is qualified with the current namespace `ns-name`."
  [ns-name s]
  (and ns-name (symbol? s) (= ns-name (namespace s))))

(defn- plain-sym [s]
  (when (symbol? s) (symbol (name s))))

(defn- norm-head-match
  "The simple head name when symbol `h` refers to a binding form in
  `allowed-ns` (unqualified, or qualified with an allowed ns or alias)."
  [h aliases allowed-ns]
  (when (symbol? h)
    (let [ns-part (namespace h)
          target (when ns-part (get aliases ns-part ns-part))]
      (when (or (nil? ns-part) (contains? allowed-ns target))
        (symbol (name h))))))

(declare walk-binding-pattern)

(defn- walk-map-pattern [pat shadowed walk]
  (let [sh* (into shadowed (keep plain-sym (l/binding-names pat)))
        entry (fn [[k v]]
                (cond
                  (= :or k) [k (if (map? v)
                                 (into (empty v) (map (fn [[s d]] [s (walk d sh*)])) v)
                                 (walk v sh*))]
                  (= :as k) [k v]
                  (and (keyword? k) (contains? #{"keys" "strs" "syms"} (name k))) [k v]
                  :else [(first (walk-binding-pattern k shadowed walk)) (walk v shadowed)]))]
    [(with-meta (into (empty pat) (map entry) pat) (meta pat)) sh*]))

(defn- walk-binding-pattern [pat shadowed walk]
  (cond
    (= '& pat) [pat shadowed]
    (symbol? pat) [pat (conj shadowed (plain-sym pat))]
    (vector? pat)
    (let [[out sh] (reduce (fn [[acc sh] el]
                             (let [[el' sh'] (walk-binding-pattern el sh walk)]
                               [(conj acc el') sh']))
                           [[] shadowed]
                           pat)]
      [(with-meta out (meta pat)) sh])
    (map? pat) (walk-map-pattern pat shadowed walk)
    :else [pat shadowed]))

(defn- walk-binding-pairs [bs shadowed walk]
  (loop [xs (seq bs)
         out []
         sh shadowed]
    (if (and xs (next xs))
      (let [b (first xs)
            init (second xs)
            init' (walk init sh)
            [b' sh'] (walk-binding-pattern b sh walk)]
        (recur (nnext xs) (conj out b' init') sh'))
      [(with-meta (into out xs) (meta bs)) sh])))

(defn- walk-seq-bindings [bs shadowed walk]
  (loop [xs (seq bs)
         out []
         sh shadowed]
    (if (and xs (next xs))
      (let [k (first xs)
            v (second xs)]
        (cond
          (and (= :let k) (vector? v))
          (let [[v' sh'] (walk-binding-pairs v sh walk)]
            (recur (nnext xs) (conj out k v') sh'))
          (contains? #{:when :while} k)
          (recur (nnext xs) (conj out k (walk v sh)) sh)
          :else
          (let [v' (walk v sh)
                [k' sh'] (walk-binding-pattern k sh walk)]
            (recur (nnext xs) (conj out k' v') sh'))))
      [(with-meta (into out xs) (meta bs)) sh])))

(defn- walk-param-vec [params shadowed walk]
  (let [n (count params)]
    (loop [i 0
           out []
           sh shadowed]
      (if (< i n)
        (let [p (nth params i)]
          (if (and (= ':- p) (< (inc i) n))
            (recur (+ i 2) (conj out p (walk (nth params (inc i)) sh)) sh)
            (let [[p' sh'] (walk-binding-pattern p sh walk)]
              (recur (inc i) (conj out p') sh'))))
        [(with-meta out (meta params)) sh]))))

(defn- walk-clause-body [rest-body shadowed walk]
  (if (and (= ':- (first rest-body)) (next rest-body))
    (list* ':- (walk (second rest-body) shadowed) (map #(walk % shadowed) (drop 2 rest-body)))
    (map #(walk % shadowed) rest-body)))

(defn- walk-fn-clause [clause shadowed walk]
  (if (and (seq? clause) (vector? (first clause)))
    (let [[params' sh'] (walk-param-vec (first clause) shadowed walk)]
      (with-meta (cons params' (walk-clause-body (rest clause) sh' walk)) (meta clause)))
    (walk clause shadowed)))

(defn- walk-fn-clauses [more shadowed walk]
  (cond
    (vector? (first more))
    (let [[params' sh'] (walk-param-vec (first more) shadowed walk)]
      (cons params' (walk-clause-body (rest more) sh' walk)))
    (and (seq more) (every? seq? more))
    (map #(walk-fn-clause % shadowed walk) more)
    :else (map #(walk % shadowed) more)))

(defn- walk-defn-tail [tail shadowed walk]
  (let [[prefix more]
        (loop [xs tail
               acc []]
          (cond
            (and (seq xs) (string? (first xs)) (next xs))
            (recur (rest xs) (conj acc (first xs)))
            (and (seq xs) (map? (first xs)) (next xs))
            (recur (rest xs) (conj acc (walk (first xs) shadowed)))
            :else [acc xs]))]
    (concat prefix (walk-fn-clauses more shadowed walk))))

(defn- walk-fn-form [h tail shadowed walk]
  (let [named? (and (seq tail) (symbol? (first tail)))
        nm (when named? (first tail))
        more (if named? (rest tail) tail)
        sh (if named? (conj shadowed (plain-sym nm)) shadowed)
        rest' (walk-fn-clauses more sh walk)]
    (apply list h (if named? (cons nm rest') rest'))))

(defn- walk-letfn-form [h tail shadowed walk]
  (if (and (seq tail) (vector? (first tail)))
    (let [specs (first tail)
          fns (keep #(when (and (seq? %) (symbol? (first %))) (plain-sym (first %))) specs)
          sh* (into shadowed fns)
          specs' (with-meta
                   (mapv (fn [sp]
                           (if (and (seq? sp) (symbol? (first sp)))
                             (with-meta (cons (first sp) (walk-fn-clauses (rest sp) sh* walk)) (meta sp))
                             (walk sp sh*)))
                         specs)
                   (meta specs))]
      (apply list h specs' (map #(walk % sh*) (rest tail))))
    (apply list h (map #(walk % shadowed) tail))))

(defn- match-arm-binders [pat]
  (cond
    (seq? pat) (vec (keep plain-sym (filter symbol? (rest pat))))
    (and (symbol? pat)
         (nil? (namespace pat))
         (seq (name pat))
         (not (Character/isUpperCase (char (first (name pat))))))
    [(plain-sym pat)]
    :else []))

(defn- walk-match-form [h tail shadowed walk]
  (if (empty? tail)
    (list h)
    (let [scrut (walk (first tail) shadowed)
          more (rest tail)
          [ty-parts arms] (if (and (= ':- (first more)) (next more))
                            [[':- (walk (second more) shadowed)] (drop 2 more)]
                            [[] more])
          arms' (map (fn [arm]
                       (if (and (seq? arm) (= 2 (count arm)))
                         (let [[pat body] arm
                               sh' (into shadowed (match-arm-binders pat))]
                           (with-meta (list pat (walk body sh')) (meta arm)))
                         (walk arm shadowed)))
                     arms)]
      (apply list h scrut (concat ty-parts arms')))))

(defn- walk-quant-form [h tail shadowed walk]
  (if (and (seq tail) (vector? (first tail)))
    (let [[bs' sh'] (loop [xs (seq (first tail))
                           out []
                           sh shadowed]
                      (if (and xs (next xs))
                        (let [x (first xs)
                              ty (walk (second xs) sh)
                              sh* (cond-> sh (symbol? x) (conj (plain-sym x)))]
                          (recur (nnext xs) (conj out x ty) sh*))
                        [(with-meta (into out xs) (meta (first tail))) sh]))]
      (apply list h bs' (map #(walk % sh') (rest tail))))
    (apply list h (map #(walk % shadowed) tail))))

(def ^:private let-like-heads
  '#{let let* loop loop* if-let when-let if-some when-some when-first with-open dotimes})

(defn- walk-norm-seq [f aliases shadowed walk]
  (let [h0 (first f)
        tail (rest f)
        core-h (norm-head-match h0 aliases #{"clojure.core"})
        defn-h (norm-head-match h0 aliases #{"clojure.core" "writ.defn"})
        match-h (norm-head-match h0 aliases #{"writ.defn" "writ.match"})
        quant-h (norm-head-match h0 aliases #{"writ.law" "writ.spec"})
        h (walk h0 shadowed)]
    (with-meta
      (cond
        (= 'quote h0) f

        (and (contains? '#{defn defn-} defn-h) (symbol? (first tail)))
        (apply list h (first tail) (walk-defn-tail (rest tail) shadowed walk))

        (contains? '#{fn fn*} core-h)
        (walk-fn-form h tail shadowed walk)

        (and (contains? let-like-heads core-h) (vector? (first tail)))
        (let [[bs' sh'] (walk-binding-pairs (first tail) shadowed walk)]
          (apply list h bs' (map #(walk % sh') (rest tail))))

        (and (contains? '#{for doseq} core-h) (vector? (first tail)))
        (let [[bs' sh'] (walk-seq-bindings (first tail) shadowed walk)]
          (apply list h bs' (map #(walk % sh') (rest tail))))

        (contains? '#{letfn letfn*} core-h)
        (walk-letfn-form h tail shadowed walk)

        (and (= 'catch core-h) (>= (count tail) 2))
        (let [[ex-ty ex-nm & body] tail
              sh' (cond-> shadowed (symbol? ex-nm) (conj (plain-sym ex-nm)))]
          (apply list h (walk ex-ty shadowed) ex-nm (map #(walk % sh') body)))

        (= 'match match-h)
        (walk-match-form h tail shadowed walk)

        (contains? '#{forall exists} quant-h)
        (walk-quant-form h tail shadowed walk)

        :else (apply list (map #(walk % shadowed) f)))
      (meta f))))

(defn normalize-names
  "Resolve qualified names the way the book's ns would: a name qualified
  with the book's own ns (or an alias of it) is a book-local name, so the
  ordering rule sees it, UNLESS its simple name is shadowed by an enclosing
  lexical binder (in which case it stays qualified with the book's ns so it
  still refers to the global rather than the local); any other alias resolves
  to its target ns, so c/eval under [clojure.core :as c] is clojure.core/eval.
  Quoted data is left alone.  The book reads its forms so, and so does a defn
  checked outside one, against the ns it is checked in (current-ns-names)."
  [form {ns-str :name :keys [aliases]}]
  (letfn [(fix [s shadowed]
            (let [ns-part (namespace s)
                  target (get aliases ns-part ns-part)
                  simple (symbol (name s))]
              (cond
                (nil? ns-part) s
                (= target ns-str) (if (contains? shadowed simple)
                                    (with-meta (symbol ns-str (name s)) (meta s))
                                    (with-meta simple (meta s)))
                (not= target ns-part) (with-meta (symbol target (name s)) (meta s))
                :else (with-meta (l/host-name s) (meta s)))))
          (walk [f shadowed]
            (cond
              (symbol? f) (fix f shadowed)
              (seq? f) (if (seq f) (walk-norm-seq f aliases shadowed walk) f)
              (vector? f) (with-meta (mapv #(walk % shadowed) f) (meta f))
              (map? f) (into (empty f) (map (fn [[k v]] [(walk k shadowed) (walk v shadowed)])) f)
              (set? f) (into (empty f) (map #(walk % shadowed)) f)
              :else f))]
    (walk form #{})))

;; --- name, arity and ordering checks -------------------------------------

(defn- check-arity! [target ar n*]
  (when (or (< n* (:min ar))
            (and (some? (:max ar)) (> n* (:max ar))))
    (cond
      (nil? (:max ar))
      (fail! "`" target "` takes at least " (:min ar)
             " argument(s) but is passed " n*)
      (= (:min ar) (:max ar))
      (fail! "`" target "` takes " (:max ar)
             " argument(s) but is passed " n*)
      :else
      (fail! "`" target "` takes between " (:min ar) " and "
             (:max ar) " argument(s) but is passed " n*))))

(defn- check-pairs! [nm target n*]
  (when-let [fixed (get pair-tails target)]
    (let [tail (- n* fixed)]
      (when (and (pos? tail) (odd? tail))
        (if (= 'assoc target)
          (fail! "`assoc` in `" nm "` takes an even number of key/vals after "
                 "the map but is passed " tail)
          (fail! "`" target "` in `" nm "` is passed an odd number of map "
                 "entries; keys and values come in pairs"))))))

(defn- type-used! [c nm]
  (fail! "`" c "` in `" nm "` is a type; a type name is not a value or a fn"))

(defn- ctor-built! [c nm]
  (fail! "`" c "` in `" nm "` is a constructor; a constructor appears only in a "
         "`match` pattern -- w/data declares a type for the checker, and a book "
         "takes data apart, it does not build it"))

(defn- check-core-call!
  "clojure.core/x is the core fn whatever the book binds."
  [{:keys [nm]} n]
  (let [target (qname-of (:name (:fn n)))
        n* (count (:args n))]
    (when-let [ar (get core-arities target)]
      (check-arity! (:name (:fn n)) ar n*))
    (check-pairs! nm target n*)))

(defn- check-var-call! [n]
  (when-not (= 1 (count (:args n)))
    (fail! "Wrong number of args to var, had: "
           (count (:args n))))
  (let [a (first (:args n))]
    (when-not (and (map? a) (= :ref (:op a))
                   (symbol? (:name a)))
      (fail! "The argument to `var` must be a symbol"))))

(defn- check-special-head!
  "Heads that are never book code: set!, a nested definition, a malformed
  var, and the JVM special forms typed.clj.analyzer parses."
  [target n]
  (cond
    (= target 'set!)
    (fail! "`set!` mutates a var; writ checks pure code, "
           "and an affine value cannot be mutated")

    (contains? nested-def-heads (name target))
    (fail! "`" target "` inside a body is not supported: "
           "a book defines names at the top level only, in book order")

    (= target 'var)
    (check-var-call! n)

    (or (contains? '#{throw new monitor-enter monitor-exit
                      reify* deftype* case* import*} target)
        (.startsWith (name target) "."))
    (fail! "`" target "` is host interop or effect code; "
           "writ checks pure data-and-functions code only")

    :else nil))

(defn- check-book-value!
  "w/data declares types for the checker only; a book takes data apart,
  it never builds it, and a type name is not a value or a fn."
  [{:keys [nm arities pset]} target]
  (when (and (not (contains? pset target)) arities
             (:ctor (get arities target)))
    (ctor-built! target nm))
  (when (and (not (contains? pset target)) arities
             (:type (get arities target)))
    (type-used! target nm)))

(defn- call-arity
  "The arity a call to target must match: book fns and ctors first, then
  the defn's own, then the core table for names the book does not bind;
  nil when a local binder or local fn shadows them."
  [{:keys [nm arities shadow pset local-fns self-ar]} target]
  (and (not (contains? pset target))
       (not (contains? local-fns target))
       (or (and arities (get arities target))
           (when (= target (qname-of nm)) self-ar)
           (when-not (and shadow
                          (contains? shadow target))
             (get core-arities target)))))

(defn- check-call-arity!
  "A book is never evaluated, so writ owns the arity contract the host
  would enforce with a runtime ArityException.  A book-bound non-fn name
  is the book's value, never the core one."
  [{:keys [nm ok] :as cx} target n]
  (when-let [ar (call-arity cx target)]
    (if (= ar :not-fn)
      (when (and (some? ok) (contains? ok target))
        (fail! "`" target "` in `" nm "` is not a function; "
               "a constant defined in this book cannot be called"))
      (check-arity! target ar (count (:args n))))))

(defn- core-pairs-target?
  "Whether a call to target reaches the core fn, so its key/value pair
  tail is checked: no param, local, local fn, book name or self binds it."
  [{:keys [nm arities shadow pset local-fns]} target]
  (and (not (contains? pset target))
       (not (contains? local-fns target))
       (not (and arities (get arities target)))
       (not= target (qname-of nm))
       (not (and shadow (contains? shadow target)))))

(defn- unknown-name?
  "Whether target is bound by nothing the defn can see: not a param,
  local, local fn, core fn, earlier book name or the defn itself."
  [{:keys [nm ok core pset local-fns]} target]
  (and (not (contains? pset target))
       (not (contains? local-fns target))
       (not (contains? core target))
       (not (contains? ok target))
       (not= target (qname-of nm))))

(defn- order-fail! [nm target]
  (fail! "`" target "` is used in `" nm
         "` but is defined later or is not a known name; "
         "Bend's defs reference earlier names only, or a name a `(declare " target
         ")` above them introduces"))

(defn- check-unqualified-call!
  "A call whose head is an unqualified name: special heads, book values,
  arity, pair tails, and with `ok` the ordering rule."
  [{:keys [nm ok] :as cx} n]
  (let [target (qname-of (:name (:fn n)))]
    (check-special-head! target n)
    (check-book-value! cx target)
    (check-call-arity! cx target n)
    (when (core-pairs-target? cx target)
      (check-pairs! nm target (count (:args n))))
    (when (and (some? ok) (not= target 'var) (unknown-name? cx target))
      (order-fail! nm target))))

(defn- check-own-ns-call!
  "A call to a kept same-ns qualified global (e.g. demo/f where a local
  shadows f): bypasses local params/binders and checks the book global or
  self directly."
  [{:keys [nm ok arities self-ar]} n]
  (let [target (qname-of (:name (:fn n)))
        ar (or (and arities (get arities target))
               (when (= target (qname-of nm)) self-ar))]
    (when (and arities (:ctor (get arities target)))
      (ctor-built! target nm))
    (when (and arities (:type (get arities target)))
      (type-used! target nm))
    (when ar
      (if (= ar :not-fn)
        (when (and (some? ok) (contains? ok target))
          (fail! "`" target "` in `" nm "` is not a function; "
                 "a constant defined in this book cannot be called"))
        (check-arity! target ar (count (:args n)))))
    (when (and (some? ok) (not (contains? ok target)) (not= target (qname-of nm)))
      (order-fail! nm target))))

(defn- check-invoke-names!
  "The ordering rule governs book-local names only: qualified symbols
  (wc/check-files, w/check) are host API, not book defs, except kept
  same-ns qualified globals.  The host, effect and nested-definition gates
  are not ordering rules, so they run standalone too."
  [cx n]
  (when (= :ref (:op (:fn n)))
    (let [s (:name (:fn n))]
      (cond
        (= "clojure.core" (namespace s)) (check-core-call! cx n)
        (nil? (namespace s)) (check-unqualified-call! cx n)
        (own-ns-ref? (:ns-name cx) s) (check-own-ns-call! cx n)
        :else nil))))

(defn- check-ref-names!
  "A value position is a use like a call: a forward def reference must
  not slip through just because it is never invoked."
  [{:keys [nm ok arities ns-name] :as cx} n]
  (let [s (:name n)
        target (qname-of s)]
    (cond
      (nil? (namespace s))
      (do (check-book-value! cx target)
          (when (and (some? ok)
                     (not (contains? '#{nil true false & var} target))
                     (unknown-name? cx target))
            (order-fail! nm target)))

      (own-ns-ref? ns-name s)
      (do (when (and arities (:ctor (get arities target))) (ctor-built! target nm))
          (when (and arities (:type (get arities target))) (type-used! target nm))
          (when (and (some? ok) (not (contains? ok target)) (not= target (qname-of nm)))
            (order-fail! nm target)))

      :else nil)))

(defn check-names
  "Check name ordering, book values, arities, and pair tails across `body-ast`."
  [nm params body-ast {:keys [ok shadow arities ns-name binders]}]
  (let [cx {:nm nm
            :ok ok
            :shadow shadow
            :arities arities
            :ns-name ns-name
            :core (if (seq shadow) (reduce disj core-names shadow) core-names)
            :pset (into #{} (comp (map qname-of) (remove nil?))
                        (concat params binders))
            :self-ar (let [ri (first (keep-indexed (fn [i p] (when (= '& p) i)) params))]
                       (if (some? ri)
                         {:min ri :max nil}
                         {:min (count params) :max (count params)}))
            :local-fns (into #{} (map (fn [f] (qname-of (:name f)))) (named-fns body-ast))}]
    (walk-ast body-ast
              (fn [n]
                (case (:op n)
                  :invoke (check-invoke-names! cx n)
                  :ref (check-ref-names! cx n)
                  nil)))))
