(ns writ.lower
  "Lower macroexpanded Clojure core forms into writ's core AST.

  The AST is small and structural:

    {:op :ref    :name sym}
    {:op :lit    :val v}
    {:op :if     :test :then :else}
    {:op :do     :stmts [...] :ret t}
    {:op :let    :bindings [[bform init] ...] :body t}
    {:op :loop   :bindings [[name init] ...] :body t}
    {:op :recur  :args [...]}
    {:op :fn     :name sym|nil :params [sym ...] :body t}
    {:op :case   :scrut t :clauses [{:test lit :body t}] :default t}
    {:op :invoke :fn t :args [t ...]}")

(declare lower)

(def ^:dynamic *locals*
  "Unqualified names bound around the form being lowered: the book's own
  top-level names, the defn's params, and every local binder in scope.
  Ported from typed.clj.analyzer's macroexpand-1: locals shadow macros, so
  a head bound here is an ordinary call and is never macroexpanded."
  #{})

(def effect-names
  "clojure.core fns and macros that are not pure data-and-functions code:
  eval and the load family, namespace and var mutation, reference state,
  concurrency, console/file I/O and randomness.  The hosts run them fine;
  writ owns the purity contract statically."
  '#{eval load load-file load-string load-reader
     require use import refer refer-clojure in-ns create-ns remove-ns
     ns-unmap ns-unalias alias intern
     alter-var-root with-redefs with-redefs-fn binding with-bindings
     with-bindings* push-thread-bindings pop-thread-bindings var-set
     alter-meta! reset-meta! set-validator! add-watch remove-watch
     atom swap! swap-vals! reset! reset-vals! compare-and-set!
     volatile! vreset! vswap!
     future future-call future-cancel promise deliver
     agent send send-off send-via await await-for restart-agent
     shutdown-agents release-pending-sends
     dosync sync ref ref-set alter commute ensure io! locking
     pmap pcalls pvalues
     print println pr prn printf newline flush read read-line slurp spit
     rand rand-int rand-nth shuffle random-uuid random-sample
     extend extend-type extend-protocol requiring-resolve
     tap> add-tap remove-tap with-open time
     resolve ns-resolve ns-publics ns-interns ns-map ns-refers ns-aliases
     ns-imports find-var find-ns all-ns the-ns})

(def interop-names
  "clojure.core macros that build host classes: they are interop, like
  typed.clj.analyzer's reify*/deftype* specials they expand to."
  '#{reify proxy proxy-super gen-class gen-interface})

(defn host-member?
  "A static member of a host class, written `Class/member`: `System/getenv`,
  `Math/abs`, `java.lang.Math/PI`.  It lowers to a qualified ref, the same
  shape as a call into another namespace, so it is told apart by its
  qualifier: a class name's last segment starts with a capital letter, and a
  Clojure namespace's does not."
  [s]
  (and (symbol? s)
       (some? (namespace s))
       (boolean (re-find #"(?:^|\.)[A-Z][^.]*$" (namespace s)))))

(defn host-name
  "A host member by the name writ keys it by: `java.lang.Math/abs` is
  `Math/abs`, as the code may write either."
  [s]
  (if (and (host-member? s) (.startsWith (namespace s) "java.lang."))
    (symbol (subs (namespace s) 10) (name s))
    s))

(defn effect-member?
  "A host member, by host-name, that is effect code however it is typed:
  the clock, the environment, threads and processes, randomness."
  [s]
  (or (contains? '#{System Runtime Thread ProcessHandle ProcessBuilder} (symbol (namespace s)))
      (contains? '#{Math/random StrictMath/random UUID/randomUUID java.util.UUID/randomUUID} s)))

(def ^:dynamic *assumed-hosts*
  "The host members, by host-name, a spec assumes signatures for: the code
  may call them, typed by the signature, as it calls an assumed fn."
  #{})

(defn effect-head?
  "An effect or interop name as written in call position:
  clojure.core-qualified, or unqualified and not shadowed by a book name
  or local."
  [h locals]
  (and (symbol? h)
       (let [n (symbol (name h))]
         (or (contains? effect-names n) (contains? interop-names n)))
       (or (= "clojure.core" (namespace h))
           (and (nil? (namespace h)) (not (contains? locals h))))))

(defn binding-names
  "Every name a binding form introduces, without markers or option data."
  [bform]
  (cond
    (= '& bform) []
    (symbol? bform) [bform]
    (vector? bform) (vec (mapcat binding-names bform))
    (map? bform) (vec (mapcat (fn [[k v]]
                                (cond
                                  (= :as k) (binding-names v)
                                  (= :or k) []
                                  (and (keyword? k) (contains? #{"keys" "strs" "syms"} (name k)))
                                  (mapv (fn [s] (symbol (name s))) v)
                                  :else (binding-names k)))
                              bform))
    :else []))

(defn transform-free
  "Rebuild form with f applied to each symbol free under bound."
  [form bound f]
  (letfn [(walk-binding [b bound]
            (cond
              (vector? b) (mapv #(walk-binding % bound) b)
              (map? b) (into (empty b)
                             (map (fn [[k v]]
                                    (cond
                                      (= :or k) [k (into (empty v)
                                                         (map (fn [[s default]] [s (walk default bound)])) v)]
                                      (and (keyword? k) (contains? #{"keys" "strs" "syms"} (name k))) [k v]
                                      (= :as k) [k v]
                                      :else [(walk-binding k bound) v])))
                             b)
              :else b))
          (walk-bindings [bs bound]
            (reduce (fn [[out bound] [b init]]
                      [(conj out (walk-binding b bound) (walk init bound))
                       (into bound (binding-names b))])
                    [[] bound] (partition 2 bs)))
          ;; a seq form: quote is left alone, and a let, quantifier or fn
          ;; binds names its body must not rewrite
          (walk-seq [form bound]
            (cond
              (= 'quote (first form)) form
              (and (contains? '#{let let* loop loop*} (first form))
                   (vector? (second form)))
              (let [[bindings bound*] (walk-bindings (second form) bound)]
                (apply list (first form) bindings (map #(walk % bound*) (drop 2 form))))
              (and (contains? '#{forall exists} (first form))
                   (vector? (second form)) (= 2 (count (second form))))
              (let [[q [x t] & body] form]
                (apply list q [x (walk t bound)] (map #(walk % (conj bound x)) body)))
              (and (contains? '#{fn fn*} (first form))
                   (vector? (second form)))
              (let [[h params & body] form
                    bound* (into bound (binding-names params))]
                (apply list h params (map #(walk % bound*) body)))
              (and (contains? '#{fn fn*} (first form))
                   (symbol? (second form)) (vector? (nth form 2 nil)))
              (let [[h nm params & body] form
                    bound* (into (conj bound nm) (binding-names params))]
                (apply list h nm params (map #(walk % bound*) body)))
              :else (apply list (map #(walk % bound) form))))
          (walk [form bound]
            (cond
              (symbol? form) (if (contains? bound form) form (f form))
              (seq? form) (walk-seq form bound)
              (vector? form) (mapv #(walk % bound) form)
              (map? form) (into (empty form) (map (fn [[k v]] [(walk k bound) (walk v bound)])) form)
              (set? form) (into (empty form) (map #(walk % bound)) form)
              :else form))]
    (walk form bound)))

(defn subst-var
  "Replace free occurrences of x with e, respecting lexical binders."
  [form x e]
  (transform-free form #{} (fn [s] (if (= x s) e s))))

(defn valid-binding-symbol?
  "A binding symbol is a simple symbol: no namespace, no dots.  Ported
  from typed.cljc.analyzer, which enforces it for every binder the
  compiler checks (fn params, let/loop bindings, catch binders, letfn
  names); writ's host is lax here, so the contract is writ's to own."
  [s]
  (and (symbol? s)
       (not (namespace s))
       (not (re-find #"\." (name s)))))

(defn- bad-binding!
  [b what]
  (throw (ex-info (str "Writ: Bad binding form: `" b "`; " what
                       " must be a simple symbol")
                  {:writ/error true :binder b})))

(declare pattern-overlap)

(defn- vector-overlap
  "pattern-overlap for a sequential pattern."
  [pat]
  (let [as? (some #{:as} pat)
        elems (loop [ps (seq pat), acc []]
                (cond
                  (empty? ps) acc
                  (= :as (first ps)) (recur (nnext ps) acc)
                  (= '& (first ps)) (recur (nnext ps) (conj acc (second ps)))
                  :else (recur (next ps) (conj acc (first ps)))))]
    (or (some pattern-overlap elems)
        (when (and as? (seq elems))
          "`:as` binds the whole value beside its elements"))))

(defn- projected-keys
  "The keys a map pattern reads, :keys/:strs/:syms names as the keys they
  stand for."
  [pat]
  (let [ns-key (fn [k s kind]
                 (let [n (name s)
                       nsp (or (namespace s) (when (keyword? k) (namespace k)))]
                   (case kind
                     :keys (keyword nsp n)
                     :strs n
                     :syms (list 'quote (symbol nsp n)))))]
    (mapcat (fn [[k v]]
              (cond
                (and (keyword? k)
                     (contains? #{"keys" "strs" "syms"} (name k)))
                (map #(ns-key k % (keyword (name k))) v)
                (or (= :as k) (= :or k)) []
                :else [v]))
            pat)))

(defn- map-overlap
  "pattern-overlap for an associative pattern."
  [pat]
  (let [projected (projected-keys pat)
        nested (keep (fn [[k _]] (when (or (vector? k) (map? k)) k)) pat)
        dup (first (filter #(> (val %) 1) (frequencies projected)))]
    (or (some pattern-overlap nested)
        (when dup (str "two binders read the key " (pr-str (key dup))))
        (when (and (contains? pat :as) (seq projected))
          "`:as` binds the whole value beside its fields"))))

(defn pattern-overlap
  "Why a destructuring pattern copies its source, or nil.  Destructuring
  consumes the source like a match: each binder takes a distinct piece, so
  two binders over the same key, or `:as` beside any other binder, copy
  it."
  [pat]
  (cond
    (vector? pat) (vector-overlap pat)
    (map? pat) (map-overlap pat)
    :else nil))

(defn- pattern-names
  "The names destructuring pattern pat binds, as the source writes them."
  [pat]
  (set (for [s (tree-seq coll? seq pat)
             :when (and (symbol? s) (not= '& s))
             n [s (symbol (name s))]]
         n)))

(defn- with-source
  "Expanded binding pairs of pattern pat over init, each name the source
  binds marked :writ/source {:pattern pat :whole g}: the pattern it
  comes from and g, the fresh name bound to init (none when init is a
  param, which a pattern in a parameter list takes apart).  A message
  shows such a name by itself, not by what the expansion binds it to."
  [pat init pairs]
  (let [names (pattern-names pat)
        whole (when-not (:writ/param (meta init)) (ffirst pairs))
        src {:pattern pat :whole whole}]
    (mapv (fn [[b i]]
            [(if (contains? names b) (vary-meta b assoc :writ/source src) b) i])
          pairs)))

(defn- destructure-bindings
  "Expand a binding vector with clojure.core/destructure, which compiles
  :as, &, keys/strs/syms and nesting into plain sequential lets and
  preserves binder metadata.  Each pair is expanded alone, as destructure
  does, so each name a pattern binds is marked with its pattern
  (with-source)."
  [bvec]
  (when (odd? (count bvec)) (clojure.core/destructure bvec))
  (vec (mapcat (fn [[pat init]]
                 (let [d (clojure.core/destructure [pat init])
                       pairs (mapv (fn [i]
                                     (let [b (nth d (* 2 i))]
                                       (when-not (valid-binding-symbol? b)
                                         (bad-binding! b "a let/loop binder"))
                                       [b (nth d (inc (* 2 i)))]))
                                   (range (quot (count d) 2)))]
                   (if (symbol? pat) pairs (with-source pat init pairs))))
               (partition 2 bvec))))

(defn- param-syms [params]
  (when-not (vector? params)
    (throw (ex-info (if (and (sequential? params) (seq params)
                             (vector? (first params)))
                      "Writ: a multi-arity `fn` is not supported; writ checks a single arity"
                      "Writ: a parameter declaration requires a vector of parameters")
                    {:writ/error true})))
  (let [ri (first (keep-indexed (fn [i p] (when (= '& p) i)) params))]
      (when (and (some? ri)
                 (or (= ri (dec (count params)))
                     (not (symbol? (get params (inc ri))))
                     (= '& (get params (inc ri)))
                     (> (count params) (+ ri 2))))
        (throw (ex-info "Writ: a rest parameter must be followed by exactly one rest name"
                        {:writ/error true})))
      (mapv (fn [p]
              (cond
                (nil? p) p
                (valid-binding-symbol? p) p
                (symbol? p) (bad-binding! p "a parameter")
                :else (throw (ex-info "Writ: only simple parameter symbols are supported"
                                      {:writ/error true :param p}))))
            (remove #{'&} params))))

(defn- arity-of-params
  "{:min :max} for a raw parameter vector; a nil max means variadic.
  Attached to every fn node so call sites can check arity without
  re-deriving it."
  [params]
  (let [ri (first (keep-indexed (fn [i p] (when (= '& p) i)) params))]
    (if (some? ri)
      {:min ri :max nil}
      {:min (count params) :max (count params)})))

(defn- lower-do [forms]
  (cond
    (empty? forms) {:op :lit :val nil}
    (= 1 (count forms)) (lower (first forms))
    :else {:op :do :stmts (mapv lower (butlast forms)) :ret (lower (last forms))}))

(defn- fresh-name
  "prefix and i as a name none of the symbols taken is: prefixi, with an
  underscore added while it is one.  Not a gensym, so a lowered form, and a
  report that names its parts, is the same however many forms were lowered
  before."
  [prefix i taken]
  (first (remove taken (iterate #(symbol (str % "_")) (symbol (str prefix i))))))

(defn plain-params
  "A parameter vector with each destructuring pattern replaced by a fresh
  name, and the body wrapped in a let that takes the pattern apart, which
  is what clojure.core/fn does: [[params] body].  The fresh name keeps the
  pattern's metadata, so a type given to the pattern types it, and is
  marked :writ/param, with the pattern as :writ/pattern, so a message can
  show the pattern in its place.  It is p__i for the pattern at index i
  (fresh-name); only the let that takes it apart reads it, so a nested
  fn's p__i shadowing it is harmless."
  [params body]
  (if (or (not (vector? params))
          (every? #(or (symbol? %) (nil? %)) params))
    [params body]
    (let [taken (set (filter symbol? params))
          ps (vec (map-indexed (fn [i p]
                                 (if (or (symbol? p) (nil? p))
                                   p
                                   (with-meta (fresh-name "p__" i taken) (assoc (meta p) :writ/param true :writ/pattern p))))
                               params))
          binds (vec (mapcat (fn [p q] (when-not (= p q) [p q])) params ps))]
      [ps (list (list* 'let binds body))])))

(defn- lower-fn [form]
  ;; (fn name? [params] body...) -- name, params and body each optional in
  ;; position; an unnamed fn still has its params and body.
  (let [tail (rest form)
        [nm tail] (if (symbol? (first tail)) [(first tail) (rest tail)] [nil tail])
        [params body] (plain-params (first tail) (rest tail))
        ps (param-syms params)]
    {:op :fn
     :name nm
     :params ps
     :writ/arity (arity-of-params params)
     :body (binding [*locals* (into (cond-> *locals* nm (conj nm))
                                    (remove nil?) ps)]
             (lower-do body))}))

(defn- lower-bindings
  "Lower destructured binding pairs in order: each init sees the binders
  before it, and the body sees them all."
  [pairs body]
  (loop [ps pairs, locals *locals*, acc []]
    (if (seq ps)
      (let [[b init] (first ps)]
        (recur (rest ps) (conj locals b)
               (conj acc [b (binding [*locals* locals] (lower init))])))
      [acc (binding [*locals* locals] (lower-do body))])))

(defn- overlaps
  "[init why] for each binding pair whose pattern copies its init."
  [bvec]
  (vec (keep (fn [[b init]] (when-let [why (pattern-overlap b)] [init why]))
             (partition 2 bvec))))

(defn- lower-let [form]
  (let [[_ bvec & body] form
        _ (when-not (vector? bvec)
            (throw (ex-info
                     (str "Writ: `" (name (first form))
                          "` requires a vector for its bindings, had: " (class bvec))
                     {:writ/error true})))
        [pairs body-ast] (lower-bindings (destructure-bindings bvec) body)]
    (cond-> {:op :let :bindings pairs :body body-ast}
      (seq (overlaps bvec)) (assoc :writ/overlaps (overlaps bvec)))))

(defn- lower-letfn [form]
  ;; (letfn [(f [ps] body) ...] body...) -- each spec becomes a let pair
  ;; bound to the equivalent named fn
  (let [[_ specs & body] form
        _ (when-not (vector? specs)
            (throw (ex-info "Writ: `letfn` requires a vector of fn specs"
                            {:writ/error true})))
        _ (doseq [spec specs]
            (when-not (and (sequential? spec)
                           (>= (count spec) 2)
                           (symbol? (first spec))
                           (vector? (second spec)))
              (throw (ex-info "Writ: a `letfn` spec must be `(name [params] body*)`"
                              {:writ/error true})))
            (when-not (valid-binding-symbol? (first spec))
              (bad-binding! (first spec) "a letfn name")))
        pairs (mapcat (fn [spec] [(first spec) (apply list 'fn* spec)]) specs)]
    ;; every spec name is in scope in every spec and the body
    (binding [*locals* (into *locals* (map first) specs)]
      (lower-let (apply list 'let (vec pairs) body)))))

(defn- lower-try [form]
  ;; (try body* (catch C b body*)* (finally expr*)?) -- the body and the
  ;; catch arms are exclusive paths, so they lower to an `if` on a literal
  ;; and join; `finally` runs on every path, so its uses are sequenced into
  ;; both branches (join takes the max, so a finally use still counts once
  ;; per path against the branch it shares)
  (let [tail (rest form)
        clause? (fn [c nm] (and (seq? c) (symbol? (first c)) (= nm (name (first c)))))
        _ (loop [ts tail seen-catch? false seen-fin? false]
            (when (seq ts)
              (let [t (first ts)]
                (cond
                  (and seen-fin? (clause? t "finally"))
                  (throw (ex-info "Writ: Only one finally clause allowed in try expression"
                                  {:writ/error true}))
                  seen-fin?
                  (throw (ex-info "Writ: the `finally` clause must be last in a `try`"
                                  {:writ/error true}))
                  (clause? t "catch")
                  (do (when (or (< (count t) 3)
                                (not (symbol? (second t)))
                                (not (symbol? (nth t 2))))
                        (throw (ex-info "Writ: a catch clause must be `(catch Class binder body*)`"
                                        {:writ/error true})))
                      (when-not (valid-binding-symbol? (nth t 2))
                        (bad-binding! (nth t 2) "a catch binder"))
                      (recur (rest ts) true seen-fin?))
                  (clause? t "finally") (recur (rest ts) seen-catch? true)
                  seen-catch?
                  (throw (ex-info "Writ: only catch or finally clauses can follow a catch in a `try`"
                                  {:writ/error true}))
                  :else (recur (rest ts) seen-catch? seen-fin?)))))
        body (remove #(or (clause? % "catch") (clause? % "finally")) tail)
        catches (filter #(clause? % "catch") tail)
        fins (filter #(clause? % "finally") tail)
        fin-asts (mapv lower (mapcat rest fins))
        wrap (fn [t] (if (seq fin-asts) {:op :do :stmts fin-asts :ret t} t))
        lower-catch (fn [c]
                      (let [[_ _ binder & cbody] c]
                        {:op :let :bindings [[binder {:op :lit :val nil}]]
                         :body (binding [*locals* (conj *locals* binder)]
                                 (lower-do cbody))}))
        else-ast (wrap (reduce (fn [acc c] {:op :if :test {:op :lit :val true}
                                             :then (lower-catch c) :else acc})
                                {:op :lit :val nil}
                                (reverse catches)))]
    {:op :if :writ/try? true :test {:op :lit :val true}
            :then (wrap (lower-do body))
            :else else-ast}))

(defn- lower-loop [form]
  (let [[_ bvec & body] form
        _ (when-not (vector? bvec)
            (throw (ex-info
                     (str "Writ: `" (name (first form))
                          "` requires a vector for its bindings, had: " (class bvec))
                     {:writ/error true})))
        ;; as clojure.core/loop: a destructured binding is one slot, a
        ;; fresh name the recur rebinds, destructured in the body
        pats (take-nth 2 bvec)
        taken (set (filter symbol? pats))
        slots (vec (map-indexed (fn [i p] (if (symbol? p) p (with-meta (fresh-name "loop__" i taken) {:writ/param true}))) pats))
        destructured (vec (mapcat (fn [p s] (when-not (symbol? p) [p s])) pats slots))
        body (if (seq destructured) [(list* 'let destructured body)] body)
        [pairs body-ast] (lower-bindings (destructure-bindings (vec (interleave slots (take-nth 2 (rest bvec))))) body)]
    (cond-> {:op :loop :bindings pairs :body body-ast}
      (seq (overlaps bvec)) (assoc :writ/overlaps (overlaps bvec)))))

(defn- lower-case [form]
  ;; (case e c1 v1 c2 v2 ... default?)
  ;; an even tail is all clauses; an odd tail's last item is the default
  (let [_ (when (< (count form) 2)
            (throw (ex-info
                     (str "Writ: Wrong number of args to case, had: " (- (count form) 1))
                     {:writ/error true})))
        _ (when (= (count form) 2)
            (throw (ex-info "Writ: `case` requires at least one clause or a default"
                            {:writ/error true})))
        scrut (second form)
        tail (drop 2 form)
        default? (odd? (count tail))
        pairs (partition 2 (if default? (butlast tail) tail))
        default (when default? (last tail))]
    {:op :case
     :scrut (lower scrut)
     :clauses (mapv (fn [[c b]] {:test c :body (lower b)}) pairs)
     ;; a false or nil default is still a default
     :default (when default? (lower default))}))

(defn- for-seq
  "(for [x xs ...] body) as the seq fns it means: a binding is a mapcat
  over its coll, or a map when it is the last and has only :when after
  it, which is a filter; :when is an if and :let a let.  nil for a
  modifier it does not read (:while), so for is macroexpanded as usual."
  [bindings body]
  (let [[b coll & more] bindings
        [mods rest-bs] (split-with (fn [[k]] (keyword? k)) (partition 2 more))
        mods (vec mods)
        rest-bs (apply concat rest-bs)
        g (gensym "for_")
        bind (fn [inner] (if (symbol? b) (list 'fn [b] inner) (list 'fn [g] (list 'let [b g] inner))))]
    (when-not (some (fn [[k]] (not (contains? #{:when :let} k))) mods)
      (if (and (empty? rest-bs) (every? (fn [[k]] (= :when k)) mods))
        (let [xs (if (seq mods)
                   (list 'clojure.core/filter (bind (cons 'and (map second mods))) coll)
                   coll)]
          (list 'clojure.core/map (bind body) xs))
        (when-let [inner (if (seq rest-bs) (for-seq rest-bs body) (list 'clojure.core/list body))]
          (list 'clojure.core/mapcat
                (bind (reduce (fn [e [k v]] (if (= :when k) (list 'if v e ()) (list 'let v e)))
                              inner (reverse mods)))
                coll))))))

(defn- doseq-mods
  "A doseq binding's :let, :when and :while modifiers wrapped around its
  body, then the step to the next element."
  [mods inner step]
  (reduce (fn [e [k v]]
            (case k
              :let (list `let v e)
              :when (list 'if v e step)
              :while (list 'if v e nil)))
          `(do ~inner ~step)
          (reverse mods)))

(defn- doseq-loop
  "(doseq [x xs ...] body) as the first/next walk it means, whatever walk the
  host's macro expands to: jolt reads a chunked seq by block, through recurs
  that do not descend and with the body written out twice.  nil for a shape
  it does not read, so doseq is macroexpanded as usual and the macro reports
  what is wrong with it."
  [bindings body]
  (let [[b coll & more] bindings
        [mods rest-bs] (split-with (fn [[k]] (keyword? k)) (partition 2 more))
        rest-bs (apply concat rest-bs)
        s (gensym)
        step `(recur (next ~s))]
    (when-not (some (fn [[k]] (not (contains? #{:let :when :while} k))) mods)
      (when-let [inner (if (seq rest-bs) (doseq-loop rest-bs body) `(do ~@body nil))]
        `(loop [~s (seq ~coll)]
           (when ~s
             (let [~b (first ~s)]
               ~(doseq-mods mods inner step))))))))

(defn- dotimes-loop
  "(dotimes [i n] body) as a count up to n read once.  The counter is a
  temporary and i a copy of it, so i keeps the quantity it was written with."
  [i n body]
  (let [c (gensym) bound (gensym)]
    `(let [~bound ~n]
       (loop [~c 0]
         (when (< ~c ~bound)
           (let [~i ~c] ~@body)
           (recur (inc ~c)))))))

(defn- lower-if [form]
  (let [fc (count form)]
    (when-not (or (= fc 3) (= fc 4))
      (throw (ex-info
               (str "Writ: Wrong number of args to if, had: " (- fc 1))
               {:writ/error true})))
    {:op :if :test (lower (second form))
     :then (lower (nth form 2))
     :else (lower (nth form 3 nil))}))

(defn- lower-for [form]
  (let [[_ bs body] form]
    (if-let [f (and (vector? bs) (even? (count bs)) (= 3 (count form))
                    (for-seq bs body))]
      (lower f)
      (lower (macroexpand-1 form)))))

(defn- lower-doseq [form]
  (let [[_ bs & body] form]
    (if-let [f (and (vector? bs) (seq bs) (even? (count bs))
                    (doseq-loop bs body))]
      (lower (list 'do f nil))
      (lower (macroexpand-1 form)))))

(defn- lower-dotimes [form]
  (let [[_ bs & body] form]
    (if (and (vector? bs) (= 2 (count bs)) (symbol? (first bs)))
      (lower (dotimes-loop (first bs) (second bs) body))
      (lower (macroexpand-1 form)))))

(defn- lower-quote [form]
  (let [fc (count form)]
    (when-not (= fc 2)
      (throw (ex-info
               (str "Writ: Wrong number of args to quote, had: " (dec fc))
               {:writ/error true})))
    {:op :lit :val (second form)}))

(defn- lower-paired
  "A cond-like macro whose clauses past the first `skip` forms are
  test/expr pairs: an odd tail is a compile error on the JVM (\"cond
  requires an even number of forms\"); jolt's cond macro crashes instead,
  so the guard lives before expansion."
  [skip form]
  (when (odd? (count (drop skip form)))
    (throw (ex-info "Writ: cond requires an even number of forms"
                    {:writ/error true})))
  (lower (macroexpand-1 form)))

(defn- unsupported-form [what]
  (fn [_]
    (throw (ex-info (str "Writ: Unsupported special form: " what)
                    {:writ/error true}))))

(def ^:private head-lowerers
  "Head symbol -> how a form with that head lowers."
  (into {}
        (for [[heads f] [['(fn fn* clojure.core/fn) lower-fn]
                         ['(let let* clojure.core/let) lower-let]
                         ['(letfn letfn* clojure.core/letfn clojure.core/letfn*) lower-letfn]
                         ['(try clojure.core/try) lower-try]
                         ['(loop loop* clojure.core/loop) lower-loop]
                         ['(if clojure.core/if) lower-if]
                         ['(do clojure.core/do) (fn [form] (lower-do (rest form)))]
                         ['(recur clojure.core/recur)
                          (fn [form] {:op :recur :args (mapv lower (rest form))})]
                         ['(case clojure.core/case) lower-case]
                         ['(for clojure.core/for) lower-for]
                         ['(doseq clojure.core/doseq) lower-doseq]
                         ['(dotimes clojure.core/dotimes) lower-dotimes]
                         ['(unquote clojure.core/unquote) (unsupported-form "unquote")]
                         ['(unquote-splicing clojure.core/unquote-splicing)
                          (unsupported-form "unquote-splicing")]
                         ['(quote clojure.core/quote) lower-quote]
                         ['(cond clojure.core/cond) (partial lower-paired 1)]
                         ['(cond-> clojure.core/cond-> cond->> clojure.core/cond->>)
                          (partial lower-paired 2)]]
              h heads]
          [h f])))

(defn- lower-macro
  "Any other head: a macro is expanded, a call is kept.  (.method x) stays
  whole so a rejection names the method; newer jolt expands it to
  (. x method)."
  [h form]
  (let [ex (if (and (symbol? h) (not= '. h) (= \. (first (name h))))
             form
             (macroexpand-1 form))]
    (if (identical? ex form)
      {:op :invoke :fn (lower h) :args (mapv lower (rest form))}
      (lower ex))))

(defn- lower-seq [form]
  (let [h (first form)]
    (if (or (and (symbol? h) (nil? (namespace h)) (contains? *locals* h)
                 (not (special-symbol? h)))
            (effect-head? h *locals*))
      ;; locals shadow macros (t.c. macroexpand-1); special forms cannot
      ;; be shadowed.  An effect head is kept whole so the effect gate
      ;; sees the name as written, not its expansion.
      {:op :invoke :fn (lower h) :args (mapv lower (rest form))}
      (if-let [f (get head-lowerers h)]
        (f form)
        (lower-macro h form)))))

(defn lower [form]
  (cond
    (symbol? form) {:op :ref :name form}
    ;; `()` is the empty list, a literal, not a call
    (and (seq? form) (empty? form)) {:op :lit :val ()}
    (seq? form) (lower-seq form)
    (vector? form) {:op :vec :items (mapv lower form)}
    (map? form)    {:op :map :keys (mapv lower (keys form))
                             :vals (mapv lower (vals form))}
    (set? form)    {:op :set :items (mapv lower form)}
    :else {:op :lit :val form}))

;; --- uniquify --------------------------------------------------------------
;;
;; Rename every binder to a fresh name so sibling scopes cannot collide --
;; tools.analyzer's uniquify-locals, the pass Typed Clojure runs before
;; checking.  After destructure, let/loop binder forms are plain symbols.
;; References are renamed along; metadata (quantities) survives.

(def ^:private !ctr (atom 0))

(defn- fresh-sym [n]
  (when (symbol? n)
    (with-meta (symbol (str (name n) "__" (swap! !ctr inc))) (meta n))))

(declare uniq)

(defn- uniq-bindings [pairs env]
  (loop [ps pairs, env env, acc []]
    (if (seq ps)
      (let [[b init] (first ps)
            init* (uniq init env)
            b* (fresh-sym b)
            env* (if b* (assoc env b b*) env)]
        (recur (rest ps) env* (conj acc [b* init*])))
      [(vec acc) env])))

(defn- uniq [ast env]
  (case (:op ast)
    :ref (if-let [r (get env (:name ast))] (assoc ast :name r) ast)
    :fn (let [nm* (fresh-sym (:name ast))
              env* (cond-> env
                     nm* (assoc (:name ast) nm*))
              ps (keep fresh-sym (:params ast))
              env* (into env* (map vector (remove nil? (:params ast)) ps))]
          (assoc ast :name nm*
                     :params (vec (mapv (fn [p p*] (if p* p* p)) (:params ast) (concat ps (repeat nil))))
                     :body (uniq (:body ast) env*)))
    (:let :loop) (let [[bs env*] (uniq-bindings (:bindings ast) env)]
                   (assoc ast :bindings bs :body (uniq (:body ast) env*)))
    :if (assoc ast :test (uniq (:test ast) env)
                   :then (uniq (:then ast) env)
                   :else (uniq (:else ast) env))
    :do (assoc ast :stmts (mapv #(uniq % env) (:stmts ast))
                :ret (uniq (:ret ast) env))
    :invoke (assoc ast :fn (uniq (:fn ast) env)
                       :args (mapv #(uniq % env) (:args ast)))
    :recur (assoc ast :args (mapv #(uniq % env) (:args ast)))
    :case (assoc ast :scrut (uniq (:scrut ast) env)
                     :clauses (mapv (fn [c] (assoc c :body (uniq (:body c) env))) (:clauses ast))
                     :default (when (:default ast) (uniq (:default ast) env)))
    :vec (assoc ast :items (mapv #(uniq % env) (:items ast)))
    :set (assoc ast :items (mapv #(uniq % env) (:items ast)))
    :map (assoc ast :keys (mapv #(uniq % env) (:keys ast))
                    :vals (mapv #(uniq % env) (:vals ast)))
    ast))

(defn uniquify
  "Rename every binder in a lowered AST to a fresh, unique name, renaming
  references along and preserving binder metadata."
  [ast]
  (uniq ast {}))
