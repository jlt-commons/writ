(ns writ.check.descent
  "Bend's descent law for writ.check: where a recursive argument comes from,
  what the branch tests above it prove, and whether that makes it a
  strictly smaller part of its own column."
  (:require [writ.check.ast :refer [fail! qname-of walk-ast ref? display gensym?]]
            [writ.types :as ty]))

;; Bend's descent law: a self-call's arguments are read left to right, each
;; passed unchanged until one is a strict subterm of ITS OWN column, and a
;; column only shrinks where a test has refined it (a match arm, in Bend).
;; Every term is traced to its origin: the frame column it copies, or the
;; column it is a strict subterm of plus what each projection step needs
;; proven.  Branch tests prove facts about columns along the path.

(def ^:private shrink-needs
  "A shrinking projection -> what its column must be proven to be: rest-like
  steps need it non-empty ((rest ()) is ()), next-like steps non-nil, and
  both need it finite ((rest (range)) never runs out); element reads need
  it non-nil.  dec is tracked separately, per depth."
  '{rest #{:empty :finite}, pop #{:empty :finite}, next #{:nil :finite},
    nnext #{:nil :finite}, butlast #{:nil :finite},
    first #{:nil}, second #{:nil}, last #{:nil}, peek #{:nil}, ffirst #{:nil}})

(defn- lit-val [a] (when (and (map? a) (= :lit (:op a))) (:val a)))

(defn- pos-int-lit? [a] (let [v (lit-val a)] (and (integer? v) (pos? v))))

(defn- core-head
  "The clojure.core fn an invoke calls, unless a param, local or book name
  binds that name."
  [t info]
  (when (and (map? t) (= :invoke (:op t)) (ref? (:fn t)))
    (let [s (:name (:fn t))]
      (when (and (or (nil? (namespace s)) (= "clojure.core" (namespace s)))
                 (not (contains? (:bound info) s)))
        (symbol (name s))))))

;; A place is a column and the path of structural reads below it, each
;; read a template like (nth % 2) or (rest %).  A fact about a place also
;; holds of every place above it: a read of nil or () is nil or (), so a
;; value below that is non-nil or non-empty leaves the ones above it
;; non-empty.

(defn- arith-step
  "shrink-step for dec, inc, - and +."
  [h args]
  (let [n (count args)
        [a b] args]
    (case h
      dec (when (= n 1) [:dec a])
      inc (when (= n 1) [:inc a])
      ;; subtracting a literal k is k decs
      - (when (and (= n 2) (pos-int-lit? b))
          (if (= 1 (lit-val b)) [:dec a] [[:sub (lit-val b)] a]))
      + (cond (and (= n 2) (= 1 (lit-val b))) [:inc a]
              (and (= n 2) (= 1 (lit-val a))) [:inc b]
              :else nil))))

(defn- read-step
  "shrink-step for a structural read; `read` builds its template."
  [h args read]
  (let [n (count args)
        [a b] args
        lit? (fn [x] (= :lit (:op x)))]
    (case h
      (rest pop next nnext butlast first second last peek ffirst)
      (when (= n 1) [(get shrink-needs h) a (read '%)])
      ;; a literal nil default cannot hand the column back: the read is
      ;; an element or nil, both below a non-nil column
      (nth get) (when (or (= n 2) (and (= n 3) (lit? (nth args 2))
                                       (nil? (lit-val (nth args 2)))))
                  [#{:nil} a (read '% b)])
      drop (when (and (= n 2) (pos-int-lit? a)) [#{:empty :finite} b (read a '%)])
      nthrest (when (and (= n 2) (pos-int-lit? b)) [#{:empty :finite} a (read '% b)])
      nthnext (when (and (= n 2) (pos-int-lit? b)) [#{:nil :finite} a (read '% b)])
      subvec (when (and (<= 2 n 3) (pos-int-lit? b))
               [#{:empty :finite} a (apply read '% (rest args))])
      nil)))

(defn- shrink-step
  "[step operand read]: step is :dec, :inc or a set of structural needs;
  read is the structural read as a template over %, nil when an argument
  other than the operand is not a literal.  A lookup with a default is not
  a step: the default can hand the value back."
  [t info]
  (let [h (core-head t info)
        args (:args t)
        lit? (fn [x] (= :lit (:op x)))
        hole? (fn [x] (= '% x))
        read (fn [& xs] (when (every? (fn [x] (or (hole? x) (lit? x))) xs)
                          (apply list h (map (fn [x] (if (hole? x) x (lit-val x))) xs))))]
    (if (contains? '#{dec inc - +} h)
      (arith-step h args)
      (read-step h args read))))

(def ^:private finite-reads
  "Reads that keep a finite collection finite."
  '#{rest pop next nnext butlast drop nthrest nthnext subvec})

(declare origin)

(defn- num-need? [need] (and (vector? need) (contains? #{:num :num-range} (first need))))

(defn- numeric-only? [o] (every? num-need? (:needs o)))

(defn- rebuild-origin
  "A tagged vector, [:Tag f1 .. fn], whose fields are the fields of one
  place, each read back at its own index, rebuilds that place: it is no
  larger than it.  The rebuilt value is always non-nil, so it never feeds
  a fact, and nothing is read below it."
  [t info stop]
  (let [items (when (and (= :vec (:op t)) (keyword? (lit-val (first (:items t)))))
                (rest (:items t)))
        os (map #(origin % info stop) items)
        at (fn [i o] (when (and o (:exact? o) (zero? (:net o 0))
                                (= (list 'nth '% (inc i)) (peek (:path o))))
                       [(:col o) (pop (:path o))]))
        places (map-indexed at os)]
    (when (and (seq items) (every? some? places) (apply = places))
      (let [[c p] (first places)]
        {:col c :net 0 :path p :strict? (boolean (seq p)) :exact? false
         :rebuilt? true :needs (into #{} (mapcat :needs) os)}))))

(defn- ref-origin [t info stop]
  (let [n (:name t)]
    (cond
      (contains? stop n) {:col n :net 0 :strict? false :needs #{} :path [] :exact? true}
      (contains? (:loops info) n) nil
      (contains? (:binds info) n) (origin (get (:binds info) n) info stop)
      :else nil)))

(def ^:private nonnil-implies-nonempty-reads
  "Structural read heads whose non-nil return value guarantees the parent
  collection is non-empty (and non-nil).  Excludes rest, drop, and nthrest,
  which return () -- non-nil -- on nil and empty collections."
  '#{next nnext nthnext butlast first second last peek ffirst nth get pop subvec})

(def ^:private nonempty-implies-nonempty-reads
  "Structural read heads whose non-empty return value guarantees the parent
  collection is non-empty (and non-nil)."
  (into nonnil-implies-nonempty-reads '#{rest drop nthrest}))

(defn- lift-place-fact
  "Propagate a :nonnil or :nonempty fact upward through structural read steps
  from deepest to shallowest; returns the resulting fact kind at the ancestor
  place, or nil if propagation cannot cross a step."
  [k steps]
  (reduce (fn [state step]
            (let [h (when (seq? step) (first step))]
              (case state
                :nonempty (if (contains? nonempty-implies-nonempty-reads h)
                            :nonempty
                            (reduced nil))
                :nonnil (if (contains? nonnil-implies-nonempty-reads h)
                          :nonempty
                          (reduced nil))
                (reduced nil))))
          k
          (reverse steps)))

(defn- exact-origin?
  "Whether origin `o` denotes the exact value at its place (not rebuilt,
  not a one-sided coercion, and not an inexact branch merge)."
  [o]
  (boolean (and o (not (:rebuilt? o)) (not (:coerced? o)) (not (false? (:exact? o))))))

(defn- branch-fact-safe?
  "Whether a merged `if-origin` of `a` and `b` over suffixes `sa` and `sb`
  soundly propagates fact kind `fact-k` (:nonnil or :nonempty) to their common
  ancestor place."
  [a b fact-k [sa sb]]
  (let [flag (if (= :nonnil fact-k) :nonnil-safe? :nonempty-safe?)]
    (boolean
     (and (zero? (:net a 0))
          (not (:rebuilt? a))
          (not (:rebuilt? b))
          (not (:coerced? a))
          (not (:coerced? b))
          (or (exact-origin? a) (flag a))
          (or (exact-origin? b) (flag b))
          (some? (lift-place-fact fact-k sa))
          (some? (lift-place-fact fact-k sb))))))

(defn- if-origin
  "Destructure's map coercion and a match's tag read branch on the
  value's shape; both branches must agree on the column."
  [t info stop]
  (let [a (origin (:then t) info stop)
        b (origin (:else t) info stop)
        coercion? (contains? '#{seq? vector? map?} (core-head (:test t) info))]
    (cond
      (and a b (= (:col a) (:col b)) (= (:net a 0) (:net b 0)))
      (let [pa (:path a)
            pb (:path b)
            common (vec (map first (take-while (fn [[x y]] (= x y)) (map vector pa pb))))
            sa (subvec (vec pa) (count common))
            sb (subvec (vec pb) (count common))]
        {:col (:col a)
         :net (:net a 0)
         :strict? (and (:strict? a) (:strict? b))
         :needs (into (:needs a) (:needs b))
         :path common
         :exact? (and (:exact? a) (:exact? b) (= pa pb))
         :nonnil-safe? (branch-fact-safe? a b :nonnil [sa sb])
         :nonempty-safe? (branch-fact-safe? a b :nonempty [sa sb])
         :rebuilt? (or (:rebuilt? a) (:rebuilt? b))})
      (and coercion? (or a b) (not (and a b)))
      (assoc (or a b) :strict? false :needs #{} :net 0 :exact? false :coerced? true)
      :else nil)))

(defn- read-origin
  "The origin of a structural read of `o`, at any depth of reads before
  it."
  [o step read]
  (when (and (zero? (:net o 0)) (:exact? o) (not-any? num-need? (:needs o)))
    (let [p (:path o)]
      {:col (:col o) :net 0 :strict? true :path (if read (conj p read) p)
       :exact? (some? read)
       :needs (into (:needs o) (map #(if (empty? p) % [:at p %])) step)})))

(defn- step-origin
  "The origin of one shrink-step applied to a value of origin `o`."
  [o step read]
  (case (if (vector? step) (first step) step)
    :dec (when (and (numeric-only? o) (not (false? (:exact? o))))
           (let [k (:net o 0)]
             (assoc o :net (inc' k) :strict? true
                    :needs (conj (:needs o) [:num k]))))
    :sub (when (and (numeric-only? o) (not (false? (:exact? o))))
           (let [k (:net o 0) d (second step)]
             (assoc o :net (+' k d) :strict? true
                    :needs (conj (:needs o) [:num-range k (+' k d)]))))
    ;; inc undoes a dec; back at (or past) the column is not smaller
    :inc (when (and (numeric-only? o) (not (false? (:exact? o))) (pos? (:net o 0)))
           (let [k (dec' (:net o 0))]
             (assoc o :net k :strict? (pos? k))))
    (read-origin o step read)))

(defn- invoke-origin [t info stop]
  (if-let [[step x read] (shrink-step t info)]
    (when-let [o (origin x info stop)]
      (step-origin o step read))
    (when (and (= 'seq (core-head t info)) (= 1 (count (:args t))))
      (origin (first (:args t)) info stop))))

(defn- origin
  "Where `t` comes from, relative to the column names in `stop`:
  {:col c :net 0 :strict? false :path []} for an unchanged copy of column
  c; {:col c :strict? true :path p :needs #{..}} for a strict subterm at
  the place [c p], where needs are what each read requires of the place
  it reads (a bare need is on the column, [:at q need] on the place
  [c q]); for a dec/inc chain, :net is how far below c the value sits and
  each dec at depth k needs [:num k] (c minus k proven positive).  :exact?
  is false when the value is at or below its place, not exactly there;
  nothing is read below such a value.  Copies, (seq x), let chains,
  destructure and match temporaries are followed; a loop binder outside
  `stop` is opaque (recur rebinds it)."
  [t info stop]
  (cond
    (ref? t) (ref-origin t info stop)
    (= :if (:op t)) (if-origin t info stop)
    (= :invoke (:op t)) (invoke-origin t info stop)
    (= :vec (:op t)) (rebuild-origin t info stop)
    :else nil))

(defn- origin-place [o]
  (if (empty? (:path o)) (:col o) [(:col o) (:path o)]))

(defn- unchanged-origin?
  "Whether origin `o` passes column `c` exactly unchanged."
  [o c]
  (and (exact-origin? o) (= c (:col o)) (not (:strict? o))
       (zero? (:net o 0)) (empty? (:path o))))

(defn- place-of
  "The place a fact about `o`'s value is about: its column, or [c path].
  Requires an exact origin so inexact branch merges never derive numeric or
  exact-value facts on a column."
  [o]
  (when (exact-origin? o) (origin-place o)))

(defn- nonnil-place-of
  "The place a :nonnil fact about `o`'s value implies is non-nil."
  [o]
  (when (and o (or (exact-origin? o) (:nonnil-safe? o))) (origin-place o)))

(defn- nonempty-place-of
  "The place a :nonempty fact about `o`'s value implies is non-empty."
  [o]
  (when (and o (or (exact-origin? o) (:nonempty-safe? o))) (origin-place o)))

(declare test-facts*)

(defn- resolve-alias-ref
  "Resolve `e` through non-loop `:binds` aliases (with cycle guard, stopping at
  frame columns in `stop`, loop binders, or names not in `:binds`), returning
  the resolved symbol or nil if the resolved operand is not a plain `:ref`."
  [e info stop]
  (loop [cur e, seen #{}]
    (when (ref? cur)
      (let [n (:name cur)]
        (cond
          (contains? seen n) nil
          (or (contains? stop n) (contains? (:loops info) n)) n
          (contains? (:binds info) n) (recur (get (:binds info) n) (conj seen n))
          :else n)))))

(defn- bound-refs
  "[refs int-refs] for a Nat bound e, or nil when e is not one: a nonnegative
  integer literal, a name known to hold a Nat (or a non-loop let alias of one),
  or (count x) of a name resolved through let aliases.  A counter that climbs
  to it stops once the names hold still."
  ([e info stop] (bound-refs e info stop #{}))
  ([e info stop seen]
   (let [v (lit-val e)]
     (cond
       (and (integer? v) (>= v 0)) [#{} #{}]
       (ref? e) (let [n (:name e)]
                  (cond
                    (contains? seen n) nil
                    (contains? (:nat info) n) [#{n} #{n}]
                    (and (contains? (:const-nats info) n)
                         (not (contains? (:loops info) n))
                         (not (contains? (:binds info) n))) [#{n} #{n}]
                    (and (not (contains? (:loops info) n))
                         (contains? (:binds info) n))
                    (bound-refs (get (:binds info) n) info stop (conj seen n))
                    :else nil))
       (and (= 'count (core-head e info)) (= 1 (count (:args e))))
       (when-let [r (resolve-alias-ref (first (:args e)) info stop)]
         [#{r} #{}])
       :else nil))))

(defn- below-facts
  "#{[:below c refs int-refs]} when x is column c itself and y an integer
  bound made of refs: x < y or x <= y, so c climbing by one runs out."
  [x y info stop]
  (let [o (origin x info stop)
        [refs int-refs] (bound-refs y info stop)]
    (if (and (exact-origin? o) refs (numeric-only? o) (zero? (:net o 0))
             (not (:strict? o)) (empty? (:path o)))
      #{[:below (:col o) refs int-refs]}
      #{})))

(defn test-facts
  "[then else]: the facts a branch test proves about columns, as sets of
  [:pos c k] / [:nonzero c k] (c minus k is positive / nonzero),
  [:at-least c bound] (c is at least bound, so c minus j is positive for
  every j below bound), [:nonempty place], [:nonnil place], [:eq c v] and
  [:below c refs] (c is below an integer bound made of the names refs)."
  [test info stop]
  (let [h (core-head test info)
        [a b] (:args test)
        ;; `and` and `or` expand to (let [g x] (if g more g)) and
        ;; (let [g x] (if g g more))
        [g x body] (when (and (= :let (:op test)) (= 1 (count (:bindings test))))
                     (let [[[g x]] (:bindings test)] [g x (:body test)]))
        g-ref? (fn [e] (and (ref? e) (= g (:name e))))]
    (cond
      (and g (= :if (:op body)) (g-ref? (:test body)) (g-ref? (:else body)))
      (let [[t1 _] (test-facts x info stop)
            [t2 _] (test-facts (:then body) info stop)]
        [(into t1 t2) #{}])

      (and g (= :if (:op body)) (g-ref? (:test body)) (g-ref? (:then body)))
      (let [[_ e1] (test-facts x info stop)
            [_ e2] (test-facts (:else body) info stop)]
        [#{} (into e1 e2)])

      (and (contains? '#{< <= > >=} h) (= 2 (count (:args test))))
      (let [[t e] (test-facts* test info stop)
            up (fn [x y] (below-facts x y info stop))]
        (if (contains? '#{< <=} h)
          [(into t (up a b)) (into e (up b a))]
          [(into t (up b a)) (into e (up a b))]))

      :else (test-facts* test info stop))))

(defn- num-place
  "[c k] when e is column c minus k, an exact numeric value; else nil."
  [e info stop]
  (let [o (origin e info stop)]
    (when (and (exact-origin? o) (numeric-only? o)) [(:col o) (:net o 0)])))

(defn- num-fact [f e info stop]
  (if-let [[c k] (num-place e info stop)] #{[f c k]} #{}))

(defn- one-fact [f c] (if c #{[f c]} #{}))

(defn- col-of [e info stop] (place-of (origin e info stop)))

(defn- nonnil-col-of [e info stop] (nonnil-place-of (origin e info stop)))

(defn- nonempty-col-of [e info stop] (nonempty-place-of (origin e info stop)))

(defn- at-least
  "e >= m: column c is at least (+' k m), so c minus j is positive for
  every j below (+' k m)."
  [e m info stop]
  (if-let [[c k] (when (pos? m) (num-place e info stop))]
    #{[:at-least c (+' k m)]}
    #{}))

(def ^:private no-facts [#{} #{}])

(defn- eq-facts
  "test-facts* for (= a b) or (== a b)."
  [a b info stop]
  (let [[e v] (cond (lit-val b) [a (lit-val b)]
                    (lit-val a) [b (lit-val a)]
                    :else [nil nil])]
    (cond
      (nil? e) no-facts
      (= 0 v) [#{} (num-fact :nonzero e info stop)]
      (integer? v) [(into (one-fact :nonnil (nonnil-col-of e info stop))
                          (if-let [[c k] (num-place e info stop)]
                            (if (zero? k) #{[:eq c v]} #{})
                            #{}))
                    #{}]
      (some? v) [(one-fact :nonnil (nonnil-col-of e info stop)) #{}]
      :else no-facts)))

(defn- literal-bound-facts
  "test-facts* for a comparison with an integer literal, which bounds the
  other side."
  [h test info stop]
  (let [int-lit (fn [x] (let [v (lit-val x)] (when (integer? v) v)))
        ka (int-lit (first (:args test)))
        kb (int-lit (second (:args test)))
        [a b] (:args test)]
    (if (not= 2 (count (:args test)))
      no-facts
      (case h
        < (cond kb [#{} (at-least a kb info stop)]
                ka [(at-least b (inc' ka) info stop) #{}]
                :else no-facts)
        > (cond kb [(at-least a (inc' kb) info stop) #{}]
                ka [#{} (at-least b ka info stop)]
                :else no-facts)
        <= (cond kb [#{} (at-least a (inc' kb) info stop)]
                 ka [(at-least b ka info stop) #{}]
                 :else no-facts)
        >= (cond kb [(at-least a kb info stop) #{}]
                 ka [#{} (at-least b (inc' ka) info stop)]
                 :else no-facts)))))

(defn- test-facts*
  "test-facts for a test that is not an and, an or or a comparison's bound."
  [test info stop]
  (let [col (fn [e] (col-of e info stop))
        nonnil-col (fn [e] (nonnil-col-of e info stop))
        nonempty-col (fn [e] (nonempty-col-of e info stop))
        h (core-head test info)
        [a b] (:args test)]
    (case h
      zero? [#{} (num-fact :nonzero a info stop)]
      pos? [(num-fact :pos a info stop) #{}]
      (integer? int? neg-int?)
      [(into (one-fact :int (col a)) (one-fact :nonnil (nonnil-col a))) #{}]
      nat-int?
      [(into (one-fact :int (col a))
             (into (one-fact :nat (col a)) (one-fact :nonnil (nonnil-col a)))) #{}]
      pos-int?
      [(into (one-fact :int (col a))
             (into (num-fact :pos a info stop) (one-fact :nonnil (nonnil-col a)))) #{}]
      (= ==) (if (= 2 (count (:args test))) (eq-facts a b info stop) no-facts)
      (< > <= >=) (literal-bound-facts h test info stop)
      (seq not-empty) [(one-fact :nonempty (nonempty-col a)) #{}]
      empty? [#{} (one-fact :nonempty (nonempty-col a))]
      nil? [#{} (one-fact :nonnil (nonnil-col a))]
      (some? coll? map? vector? seq? sequential? list? set? string? contains?)
      [(one-fact :nonnil (nonnil-col a)) #{}]
      not (let [[t e] (test-facts a info stop)] [e t])
      ;; any other test: a truthy value is non-nil
      (if (or (ref? test) (origin test info stop))
        [(one-fact :nonnil (nonnil-col test)) #{}]
        no-facts))))

(defn case-clause-facts
  "Facts a `case` clause proves: when its test constants are all non-nil,
  the scrutinee is non-nil there, and so is every place above it -- (first
  nil) is nil."
  [ast clause info stop]
  (let [test (:test clause)
        consts (if (seq? test) test [test])
        place (nonnil-place-of (origin (:scrut ast) info stop))]
    (if (and place (seq consts) (every? some? consts))
      #{[:nonnil place]}
      #{})))

(defn- split-place [place] (if (vector? place) place [place []]))

(defn- prefix? [p q]
  (and (<= (count p) (count q)) (= (seq p) (seq (take (count p) q)))))

(defn- place-proven?
  "A fact of one of `kinds` at the place [c p], or propagated upward from a
  descendant place [c fp] across read steps whose non-nil/non-empty result
  guarantees the parent is non-empty."
  [kinds c p facts]
  (some (fn [[k place]]
          (when (contains? #{:nonnil :nonempty} k)
            (let [[fc fp] (split-place place)]
              (when (and (= fc c) (prefix? p fp))
                (when-let [lifted (lift-place-fact k (subvec (vec fp) (count p)))]
                  (contains? kinds lifted))))))
        facts))

(defn- int-column?
  "Whether column c is guaranteed to hold an integer here (by an explicit
  integer? guard fact or by its Int/Nat column type), recording :int-used."
  [c facts info]
  (or (contains? facts [:int c])
      (when (or (contains? (:int info) c) (contains? (:nat info) c))
        (when-let [u (:int-used info)] (swap! u conj c))
        true)))

(defn- num-step-proven? [c k facts info]
  (or (contains? facts [:pos c k])
      (some (fn [[kind fc bound]]
              (and (= :at-least kind) (= c fc) (< k bound)))
            facts)
      (when (and (or (contains? (:nat info) c) (contains? facts [:nat c]))
                 (contains? facts [:nonzero c k]))
        (when (and (contains? (:nat info) c) (not (contains? facts [:nat c])))
          (when-let [u (:nat-used info)] (swap! u conj c)))
        true)))

(defn- num-range-proven?
  "Whether every integer j with lo <= j < hi satisfies num-step-proven? for c
  without allocating (range (- hi lo))."
  [{:keys [c lo hi]} facts info]
  (let [best (reduce (fn [m [kind fc bound]]
                       (if (and (= :at-least kind) (= c fc) (or (nil? m) (> bound m)))
                         bound
                         m))
                     nil facts)
        start (if (and best (> best lo)) best lo)]
    (or (>= start hi)
        (and (<= (-' hi start) (count facts))
             (loop [j start]
               (cond
                 (>= j hi) true
                 (num-step-proven? c j facts info) (recur (inc' j))
                 :else false))))))

(defn- proven? [need c facts info]
  (if (num-need? need)
    (and (int-column? c facts info)
         (if (= :num-range (first need))
           (num-range-proven? {:c c :lo (second need) :hi (nth need 2)} facts info)
           (num-step-proven? c (second need) facts info)))
    (let [[p need] (if (vector? need) [(second need) (nth need 2)] [[] need])]
      (case need
        :empty (place-proven? #{:nonempty} c p facts)
        :nil (place-proven? #{:nonnil :nonempty} c p facts)
        ;; below the column, only reads that keep a collection finite
        :finite (when (and (contains? (:finite info) c)
                           (every? #(contains? finite-reads (first %)) p))
                  (when-let [u (:finite-used info)] (swap! u conj c))
                  true)))))

(declare nat-expr? int-expr? deep-finite-expr? finite-expr?)

(defn- nat-invoke? [t facts info nats]
  (let [h (core-head t info)
        args (:args t)]
    (case h
      count (= 1 (count args))
      inc (and (= 1 (count args)) (nat-expr? (first args) facts info nats))
      (+ * min max) (and (seq args) (every? #(nat-expr? % facts info nats) args))
      (dec -) (when-let [o (origin t info nats)]
                (and (exact-origin? o)
                     (numeric-only? o)
                     (contains? nats (:col o))
                     (let [pinfo (assoc (dissoc info :nat-used :int-used) :nat nats :int nats)]
                       (every? #(proven? % (:col o) facts pinfo) (:needs o)))))
      false)))

(defn nat-expr?
  "Whether AST node `t` is guaranteed to evaluate to a nonnegative integer,
  assuming every name in `nats` holds one and `facts` hold."
  [t facts info nats]
  (let [v (lit-val t)]
    (cond
      (and (integer? v) (>= v 0)) true
      (ref? t) (let [n (:name t)]
                 (or (contains? nats n)
                     (and (contains? (:const-nats info) n)
                          (not (contains? (:loops info) n))
                          (not (contains? (:binds info) n)))
                     (contains? facts [:nat n])
                     (when-let [init (and (not (contains? (:loops info) n))
                                          (get (:binds info) n))]
                       (nat-expr? init facts info nats))))
      (= :invoke (:op t)) (nat-invoke? t facts info nats)
      (= :if (:op t))
      (let [[ft fe] (test-facts (:test t) info nats)]
        (and (nat-expr? (:then t) (into facts ft) info nats)
             (nat-expr? (:else t) (into facts fe) info nats)))
      :else false)))

(defn- int-invoke? [t facts info ints]
  (let [h (core-head t info)
        args (:args t)]
    (case h
      count (= 1 (count args))
      (inc dec) (and (= 1 (count args)) (int-expr? (first args) facts info ints))
      (+ - * min max) (and (seq args) (every? #(int-expr? % facts info ints) args))
      (quot rem mod) (and (= 2 (count args)) (every? #(int-expr? % facts info ints) args))
      false)))

(defn int-expr?
  "Whether AST node `t` is guaranteed to evaluate to an integer,
  assuming every name in `ints` holds one and `facts` hold."
  [t facts info ints]
  (let [v (lit-val t)]
    (cond
      (integer? v) true
      (ref? t) (let [n (:name t)]
                 (or (contains? ints n)
                     (and (contains? (:const-ints info) n)
                          (not (contains? (:loops info) n))
                          (not (contains? (:binds info) n)))
                     (contains? facts [:int n])
                     (when-let [init (and (not (contains? (:loops info) n))
                                          (get (:binds info) n))]
                       (int-expr? init facts info ints))))
      (= :invoke (:op t)) (int-invoke? t facts info ints)
      (= :if (:op t))
      (let [[ft fe] (test-facts (:test t) info ints)]
        (and (int-expr? (:then t) (into facts ft) info ints)
             (int-expr? (:else t) (into facts fe) info ints)))
      :else false)))

(defn preserved-nats
  "The subset of (:nat info) that stays nonnegative across every loop init
  and every recorded recursive call or recur in (:nat-calls info)."
  [info]
  (let [calls (some-> (:nat-calls info) deref)
        loop-inits (:loop-inits info)]
    (loop [nats (:nat info)]
      (let [drop-init (keep (fn [[b init]]
                              (when (and (contains? nats b)
                                         (not (nat-expr? init #{} info nats)))
                                b))
                            loop-inits)
            drop-call (for [{:keys [names args idx facts]} calls
                            j (range (inc idx) (count args))
                            :let [c (nth names j nil)]
                            :when (and c (contains? nats c)
                                       (not (nat-expr? (nth args j) facts info nats)))]
                        c)
            bad (into (set drop-init) drop-call)]
        (if (empty? bad) nats (recur (reduce disj nats bad)))))))

(defn- preserved-domain
  "Greatest fixpoint of `init-set` preserved across every loop init and
  every recorded recursive call or recur in (:nat-calls info)."
  [info init-set expr-fn]
  (let [calls (some-> (:nat-calls info) deref)
        loop-inits (:loop-inits info)]
    (loop [dom init-set]
      (let [drop-init (keep (fn [[b init]]
                              (when (and (contains? dom b)
                                         (not (expr-fn init #{} info dom)))
                                b))
                            loop-inits)
            drop-call (for [{:keys [names args facts]} calls
                            [j a] (map-indexed vector args)
                            :let [c (nth names j nil)]
                            :when (and c (contains? dom c)
                                       (not (expr-fn a facts info dom)))]
                        c)
            bad (into (set drop-init) drop-call)]
        (if (empty? bad) dom (recur (reduce disj dom bad)))))))

(defn preserved-ints
  "The subset of (:int info) that stays an integer across every loop init
  and every recorded recursive call or recur in (:nat-calls info)."
  [info]
  (preserved-domain info (into (or (:int info) #{}) (:nat info)) int-expr?))

(defn- finite-range? [args _fin? int?]
  (case (count args)
    1 (int? (first args))
    2 (and (int? (first args)) (int? (second args)))
    3 (and (int? (first args)) (int? (second args))
           (let [s (lit-val (nth args 2))]
             (and (integer? s) (not (zero? s)))))
    false))

(let [always (fn [_ _ _] true)
      unary (fn [args ok? _] (and (= 1 (count args)) (ok? (first args))))
      second-arg (fn [args ok? _] (and (= 2 (count args)) (ok? (second args))))
      first-of-2 (fn [args ok? _] (and (= 2 (count args)) (ok? (first args))))
      first-at-least-1 (fn [args ok? _] (and (<= 1 (count args)) (ok? (first args))))
      all-args (fn [args ok? _] (every? ok? args))
      any-rest (fn [args ok? _] (and (<= 2 (count args)) (boolean (some ok? (rest args)))))
      lookup (fn [args ok? _]
               (let [n (count args)]
                 (and (<= 2 n 3) (ok? (first args)) (or (= 2 n) (ok? (nth args 2))))))
      min-max (fn [args ok? _]
                (or (<= 2 (count args))
                    (and (= 1 (count args)) (ok? (first args)))))
      shared (merge
              (zipmap '[seq vec set rest next nnext butlast pop distinct reverse vals keys] (repeat unary))
              (zipmap '[drop filter filterv remove take-while drop-while] (repeat second-arg))
              (zipmap '[nthrest nthnext] (repeat first-of-2))
              {'range finite-range?
               'subvec (fn [args ok? _] (and (<= 2 (count args) 3) (ok? (first args))))
               'sort (fn [args ok? _] (and (<= 1 (count args) 2) (ok? (last args))))
               'sort-by (fn [args ok? _] (and (<= 2 (count args) 3) (ok? (last args))))
               'into (fn [args ok? _] (and (<= 1 (count args) 2) (every? ok? args)))})]
  (def ^:private deep-call-rules
    (merge shared
           (zipmap '[count inc dec + - * quot rem mod] (repeat always))
           (zipmap '[min max] (repeat min-max))
           (zipmap '[first second last peek ffirst] (repeat unary))
           (zipmap '[nth get get-in] (repeat lookup))
           (zipmap '[vector list hash-set hash-map array-map sorted-set sorted-map
                     conj cons assoc dissoc disj concat merge zipmap]
                   (repeat all-args))
           {'repeat (fn [args ok? int?] (and (= 2 (count args)) (int? (first args)) (ok? (second args))))
            'take second-arg}))
  (def ^:private finite-call-rules
    (merge shared
           (zipmap '[vector list hash-set hash-map array-map sorted-set sorted-map] (repeat always))
           (zipmap '[assoc dissoc disj] (repeat first-at-least-1))
           (zipmap '[concat merge] (repeat all-args))
           (zipmap '[map mapv] (repeat any-rest))
           {'cons second-arg
            'keep second-arg
            'repeat (fn [args _ int?] (and (= 2 (count args)) (int? (first args))))
            'take (fn [args ok? int?] (and (= 2 (count args)) (or (ok? (second args)) (int? (first args)))))
            'conj (fn [args ok? _] (or (zero? (count args)) (ok? (first args))))
            'zipmap (fn [args ok? _] (and (= 2 (count args)) (or (ok? (first args)) (ok? (second args)))))
            'merge-with (fn [args ok? _] (and (<= 1 (count args)) (every? ok? (rest args))))})))

(defn- branch-domain?
  "Evaluate `expr-fn` across :do, :let, :if, and :case AST nodes."
  [expr-fn t info {:keys [facts dom]}]
  (case (:op t)
    :do (expr-fn (:ret t) facts info dom)
    :let (let [[info' dom']
               (reduce (fn [[inf d] [b init]]
                         (let [bn (qname-of b)
                               inf' (update inf :binds dissoc bn)]
                           [inf' (if (expr-fn init facts inf d) (conj d bn) (disj d bn))]))
                       [info dom] (:bindings t))]
           (expr-fn (:body t) facts info' dom'))
    :if (let [[ft fe] (test-facts (:test t) info dom)]
          (and (expr-fn (:then t) (into facts ft) info dom)
               (expr-fn (:else t) (into facts fe) info dom)))
    :case (and (every? #(expr-fn (:body %) facts info dom) (:clauses t))
               (or (nil? (:default t)) (expr-fn (:default t) facts info dom)))
    false))

(defn- deep-invoke? [t facts info deeps]
  (let [h (core-head t info)
        args (:args t)
        n (count args)
        deep? #(deep-finite-expr? % facts info deeps)
        ints (into (or (:int info) #{}) (:nat info))
        int? #(int-expr? % facts info ints)]
    (if (and (keyword? (lit-val (:fn t))) (<= 1 n 2))
      (and (deep? (first args)) (or (= 1 n) (deep? (second args))))
      (if-let [rule (get deep-call-rules h)]
        (boolean (rule args deep? int?))
        false))))

(defn- deep-ref? [t facts info deeps]
  (let [n (:name t)]
    (or (contains? deeps n)
        (contains? (:int info) n)
        (contains? (:nat info) n)
        (and (contains? (:const-ints info) n)
             (not (contains? (:loops info) n))
             (not (contains? (:binds info) n)))
        (when-let [init (and (not (contains? (:loops info) n))
                             (get (:binds info) n))]
          (deep-finite-expr? init facts (update info :binds dissoc n) deeps)))))

(defn deep-finite-expr?
  "Whether AST node `t` is guaranteed to evaluate to a hereditarily finite
  value (no infinite lazy seq anywhere inside), assuming every name in `deeps`
  holds one and `facts` hold."
  [t facts info deeps]
  (case (:op t)
    :lit true
    (:vec :set) (every? #(deep-finite-expr? % facts info deeps) (:items t))
    :map (and (every? #(deep-finite-expr? % facts info deeps) (:keys t))
              (every? #(deep-finite-expr? % facts info deeps) (:vals t)))
    :ref (deep-ref? t facts info deeps)
    :invoke (deep-invoke? t facts info deeps)
    (branch-domain? deep-finite-expr? t info {:facts facts :dom deeps})))

(defn- finite-invoke? [t facts info finites]
  (let [h (core-head t info)
        args (:args t)
        n (count args)
        fin? #(finite-expr? % facts info finites)
        deeps (or (:deep-finites info) #{})
        deep? #(deep-finite-expr? % facts info deeps)
        ints (into (or (:int info) #{}) (:nat info))
        int? #(int-expr? % facts info ints)]
    (cond
      (and (keyword? (lit-val (:fn t))) (<= 1 n 2))
      (and (deep? (first args)) (or (= 1 n) (fin? (second args))))

      (and (contains? '#{get get-in nth} h) (<= 2 n 3))
      (and (deep? (first args)) (or (= 2 n) (fin? (nth args 2))))

      (and (contains? '#{first second last peek ffirst} h) (= 1 n))
      (deep? (first args))

      :else (if-let [rule (get finite-call-rules h)]
              (boolean (rule args fin? int?))
              false))))

(defn finite-expr?
  "Whether AST node `t` is guaranteed to evaluate to a finite collection (or
  nil), assuming every name in `finites` holds one and `facts` hold."
  [t facts info finites]
  (case (:op t)
    :lit (let [v (:val t)] (or (nil? v) (string? v) (coll? v)))
    (:vec :map :set) true
    :ref (let [n (:name t)]
           (or (contains? finites n)
               (when-let [init (and (not (contains? (:loops info) n))
                                    (get (:binds info) n))]
                 (finite-expr? init facts (update info :binds dissoc n) finites))))
    :invoke (finite-invoke? t facts info finites)
    (branch-domain? finite-expr? t info {:facts facts :dom finites})))

(defn preserved-deep-finites
  "The subset of (:deep-finites info) that stays hereditarily finite across
  every loop init and every recorded recursive call or recur in (:nat-calls info)."
  [info]
  (let [info* (assoc info :int (preserved-ints info) :nat #{})]
    (preserved-domain info* (or (:deep-finites info) #{}) deep-finite-expr?)))

(defn preserved-finites
  "The subset of (:finite info) that stays a finite collection across every
  loop init and every recorded recursive call or recur in (:nat-calls info)."
  [info]
  (let [info* (assoc info :int (preserved-ints info) :nat #{}
                     :deep-finites (preserved-deep-finites info))]
    (preserved-domain info* (or (:finite info) #{}) finite-expr?)))

(declare passed-unchanged?)

(defn- check-climb-consistency!
  "Reject calls that mix climbing and decreasing on the same column, or fail
  to keep a climbing bound unchanged across every same-frame call at or after
  the climbing column."
  [info]
  (let [calls (some-> (:nat-calls info) deref)]
    (doseq [[[names c] cs] (group-by (juxt :names :col) calls)
            :let [climbs (filter :climb-refs cs)
                  drops (remove :climb-refs cs)]]
      (when (and (seq climbs) (seq drops))
        (fail! "recursive calls both climb and decrease on `" (display c) "`"))
      (when (seq climbs)
        (let [ci (apply min (map :idx climbs))
              all-refs (into #{} (mapcat :climb-refs) climbs)
              same-frame (filter #(and (= names (:names %)) (>= (:idx %) ci)) calls)]
          (doseq [{:keys [os outer]} same-frame
                  r all-refs]
            (when-not (passed-unchanged? {:names names :os os :outer outer} r)
              (fail! "recursive call modifies climbing bound `" (display r) "`"))))))))

(defn check-nat-preservation!
  "Every column whose Nat, Int, or finite-collection domain was relied on must
  stay in that domain across every loop init and recursive call, and no column
  may mix climbing with decreasing."
  [info]
  (check-climb-consistency! info)
  (when-let [used (seq (some-> (:nat-used info) deref))]
    (let [good (preserved-nats info)]
      (doseq [c (sort-by str used)]
        (when-not (contains? good c)
          (fail! "recursive call does not preserve Nat `" (display c)
                 "`, which another call relies on with a zero test")))))
  (when-let [used (seq (some-> (:int-used info) deref))]
    (let [good (preserved-ints info)]
      (doseq [c (sort-by str used)]
        (when-not (contains? good c)
          (fail! "recursive call does not preserve integer `" (display c)
                 "`, which another call relies on for numeric descent")))))
  (when-let [used (seq (some-> (:finite-used info) deref))]
    (let [good (preserved-finites info)]
      (doseq [c (sort-by str used)]
        (when-not (contains? good c)
          (fail! "recursive call does not preserve finite collection `" (display c)
                 "`, which another call relies on for collection descent"))))))

(declare check-descent!)

(defn strict-descent
  "Returns {:nat? bool :int? bool :finite? bool} when arg descends at param i
  (without climbing), or nil if it does not descend."
  [{:keys [nm params arg i facts info]}]
  (let [nat-used (atom #{})
        int-used (atom #{})
        finite-used (atom #{})
        dinfo (assoc (dissoc info :nat-calls)
                     :nat-used nat-used :int-used int-used
                     :finite-used finite-used :no-climb? true)
        args (assoc (mapv (fn [p] {:op :ref :name p}) params) i arg)
        p (qname-of (nth params i))]
    (when (try (check-descent! {:nm nm :args args :names (mapv qname-of params)
                                :facts facts :info dinfo :outer #{}})
               true
               (catch clojure.lang.ExceptionInfo _ false))
      {:nat? (contains? @nat-used p)
       :int? (contains? @int-used p)
       :finite? (contains? @finite-used p)})))

(defn- restrict-domain-info [info k dropped {:keys [from from-params good-ints good-deeps]}]
  (let [drop-of (fn [dom] (keep-indexed #(when-not (contains? dom [from %1]) %2) from-params))]
    (case k
      :int (-> info
               (update :int #(reduce disj % dropped))
               (update :nat #(reduce disj % dropped)))
      :nat (update info :nat #(reduce disj % dropped))
      :deep-finites (let [info' (cond-> (update info :deep-finites #(reduce disj % dropped))
                                  good-ints (-> (update :int #(reduce disj % (drop-of good-ints)))
                                                (update :nat #(reduce disj % (drop-of good-ints)))))]
                      (assoc info' :int (preserved-ints info') :nat #{}))
      :finite (let [info' (cond-> (update info :finite #(reduce disj % dropped))
                            good-ints (-> (update :int #(reduce disj % (drop-of good-ints)))
                                          (update :nat #(reduce disj % (drop-of good-ints))))
                            good-deeps (update :deep-finites #(reduce disj % (drop-of good-deeps))))]
                (assoc info' :int (preserved-ints info') :nat #{}
                       :deep-finites (preserved-deep-finites info'))))))

(defn- group-good-domain
  "Greatest fixpoint of #{[fn-name param-idx]} preserved across all calls in es
  for domain key k (:nat, :int, :deep-finites, or :finite)."
  [fn-infos es {:keys [k preserved-fn expr-fn good-ints good-deeps]}]
  (let [init (into #{} (for [[m {:keys [params info]}] fn-infos
                             [i p] (map-indexed vector params)
                             :when (contains? (get info k) p)]
                         [m i]))]
    (loop [dom init]
      (let [bad (into #{}
                      (for [{:keys [from to from-params args facts info]} es
                            :let [dropped (keep-indexed #(when-not (contains? dom [from %1]) %2) from-params)
                                  info' (restrict-domain-info info k dropped
                                                              {:from from :from-params from-params
                                                               :good-ints good-ints :good-deeps good-deeps})
                                  local (preserved-fn info')]
                            [j a] (map-indexed vector args)
                            :when (and (contains? dom [to j])
                                       (not (expr-fn a facts info' local)))]
                        [to j]))]
        (if (empty? bad) dom (recur (reduce disj dom bad)))))))

(defn check-group-nats!
  "Compute the greatest fixpoints of #{[fn-name param-idx]} preserved as Nat,
  Int, and finite collections across all calls in es, verify each member's own
  descents under that restriction, and return {:nats ... :ints ... :finites ...}."
  [es]
  (let [fn-infos (into {} (map (fn [e] [(:from e) {:params (:from-params e) :info (:info e)}])) es)
        good-nats (group-good-domain fn-infos es {:k :nat :preserved-fn preserved-nats :expr-fn nat-expr?})
        good-ints (group-good-domain fn-infos es {:k :int :preserved-fn preserved-ints :expr-fn int-expr?})
        good-deeps (group-good-domain fn-infos es {:k :deep-finites :preserved-fn preserved-deep-finites
                                                   :expr-fn deep-finite-expr? :good-ints good-ints})
        good-finites (group-good-domain fn-infos es {:k :finite :preserved-fn preserved-finites
                                                     :expr-fn finite-expr? :good-ints good-ints
                                                     :good-deeps good-deeps})]
    (doseq [[m {:keys [params info]}] fn-infos
            :let [drop-nat (keep-indexed #(when-not (contains? good-nats [m %1]) %2) params)
                  drop-int (keep-indexed #(when-not (contains? good-ints [m %1]) %2) params)
                  drop-deep (keep-indexed #(when-not (contains? good-deeps [m %1]) %2) params)
                  drop-fin (keep-indexed #(when-not (contains? good-finites [m %1]) %2) params)]]
      (check-nat-preservation! (-> info
                                   (update :nat #(reduce disj % drop-nat))
                                   (update :int #(reduce disj % drop-int))
                                   (update :deep-finites #(reduce disj % drop-deep))
                                   (update :finite #(reduce disj % drop-fin)))))
    {:nats good-nats :ints good-ints :finites good-finites}))

(defn group-call-entry
  "Build a *group-calls* entry for a call from `self` to `callee`."
  [{:keys [self callee params args facts info]}]
  (let [entries (for [i (range (count params)), j (range (count args))
                      :let [a (nth args j)
                            p (nth params i)
                            k (if (and (ref? a) (nil? (namespace (:name a))) (= (:name a) (qname-of p)))
                                :equal
                                (strict-descent {:nm self :params params :arg a :i i :facts facts :info info}))]
                      :when k]
                  [[i j] k])]
    {:from (qname-of self) :to callee
     :from-params (mapv qname-of params) :args args :facts facts :info info
     :strict-nat (into #{} (keep (fn [[ij k]] (when (and (map? k) (:nat? k)) ij))) entries)
     :strict-int (into #{} (keep (fn [[ij k]] (when (and (map? k) (:int? k)) ij))) entries)
     :strict-finite (into #{} (keep (fn [[ij k]] (when (and (map? k) (:finite? k)) ij))) entries)
     :matrix (into {} (map (fn [[ij k]] [ij (if (= :equal k) :equal :strict)])) entries)}))

(defn- acyclic?
  "Has the graph of edges [from to] no cycle?"
  [edges]
  (let [succ (reduce (fn [m [a b]] (update m a (fnil conj #{}) b)) {} edges)]
    (letfn [(cyclic-from? [n path]
              (or (contains? path n)
                  (some #(cyclic-from? % (conj path n)) (get succ n))))]
      (not-any? #(cyclic-from? % #{}) (keys succ)))))

(defn- self-edge-ok?
  "A self-edge `from == to` that keeps `d(from)` `:equal` must still strictly
  decrease on some other diagonal parameter column of `from` whose domain is
  preserved across the group."
  [{:keys [from matrix strict-nat strict-int strict-finite]} di {:keys [nats ints finites]}]
  (or (= :strict (get matrix [di di]))
      (boolean
       (some (fn [[[i j] kind]]
               (and (= i j) (not= i di) (= :strict kind)
                    (or (not (contains? strict-nat [i j])) (contains? nats [from i]))
                    (or (not (contains? strict-int [i j])) (contains? ints [from i]))
                    (or (not (contains? strict-finite [i j])) (contains? finites [from i]))))
             matrix))))

(defn group-terminates?
  "Whether a mutually recursive group `members` with calls `es` and parameter
  counts `nparams` admits a valid choice of one parameter per member."
  [members es nparams]
  (let [{good-nats :nats good-ints :ints good-finites :finites :as domains} (check-group-nats! es)
        space (reduce * 1 (map #(nparams % 0) members))
        choices (reduce (fn [acc m] (for [c acc, i (range (nparams m 0))] (assoc c m i)))
                        [{}] members)
        ok? (fn [d]
              (and (every? (fn [{:keys [from to matrix strict-nat strict-int strict-finite] :as edge}]
                             (let [ij [(d from) (d to)]]
                               (and (contains? matrix ij)
                                    (or (not (contains? strict-nat ij))
                                        (contains? good-nats [from (d from)]))
                                    (or (not (contains? strict-int ij))
                                        (contains? good-ints [from (d from)]))
                                    (or (not (contains? strict-finite ij))
                                        (contains? good-finites [from (d from)]))
                                    (or (not= from to)
                                        (self-edge-ok? edge (d from) domains)))))
                           es)
                   (acyclic? (for [{:keys [from to matrix]} es
                                   :when (and (not= from to) (= :equal (get matrix [(d from) (d to)])))]
                               [from to]))))]
    (and (<= space 4096) (boolean (some ok? choices)))))

(defn- literal-smaller? [a c facts]
  (let [v (lit-val a)]
    (and (integer? v) (>= v 0)
         (some (fn [f] (and (= :eq (first f)) (= c (second f)) (< v (nth f 2))))
               facts))))

(defn- place-text
  "The place [c p] as the Clojure form that reads it."
  [c p]
  (reduce (fn [e read] (map (fn [x] (if (= '% x) e x)) read)) (display c) p))

(defn- need-text [need c]
  (if (num-need? need)
    (let [c (display c)
          k (second need)
          hi (when (= :num-range (first need)) (nth need 2))
          v (cond
              hi (str "`" c "` is at least " hi)
              (zero? k) (str "`" c "` is positive")
              :else (str "`" c "` minus " k " is positive"))]
      (str "`" c "` must be an integer (type `Int`/`Nat` or an `integer?` guard) "
           "and first be tested so that " v " (a `pos?`/`>`/`>=` test, or a `zero?` "
           "test when `" c "` is a Nat)"))
    (let [[p need] (if (vector? need) [(second need) (nth need 2)] [[] need])
          c (pr-str (place-text c p))]
      (case need
        :empty (str "`" c "` must first be tested non-empty (a `seq` or `empty?` test)")
        :nil (str "`" c "` must first be tested non-nil (a truthiness, `some?` or `seq` test)")
        :finite (str "`" c "` must be a finite collection: give it the type (List T), "
                     "(Vec T), (Set T), (Map K V) or a datatype -- with `ann` in a "
                     "spec, or an annotation -- a lazy seq may never run out")))))

(defn- passed-unchanged?
  "Whether bound ref n stays unchanged across this call: if n is a slot of
  names, the argument in that slot must pass n itself with an exact origin;
  otherwise n must be strictly outside the recursive frame (in outer)."
  [{:keys [names os outer]} n]
  (let [j (.indexOf ^java.util.List names n)]
    (if (neg? j)
      (contains? outer n)
      (unchanged-origin? (nth os j nil) n))))

(defn- note-int-refs! [info int-refs]
  (when-let [u (:int-used info)]
    (doseq [r int-refs]
      (when (or (contains? (:int info) r) (contains? (:nat info) r))
        (swap! u conj r)))))

(defn- matching-below [c frame-call facts]
  (first (filter (fn [[k fc refs _]]
                   (and (= :below k) (= c fc)
                        (every? #(passed-unchanged? frame-call %) refs)))
                 facts)))

(defn- climbs?
  "(inc c) under c < bound, the bound's names held still: bound minus c
  shrinks, and c, an integer, runs out. Returns the bound's refs set when it
  climbs, else nil."
  [{:keys [names args os facts info outer]} i]
  (let [c (nth names i nil)
        [step x] (when-not (:no-climb? info) (shrink-step (nth args i) info))]
    (when (and c (= :inc step) (ref? x) (= c (:name x)) (int-column? c facts info))
      (when-let [[_ _ refs int-refs] (matching-below c {:names names :os os :outer outer} facts)]
        (note-int-refs! info int-refs)
        refs))))

(defn- check-needs!
  "Every need of the shrinking argument at idx must be proven by a guard."
  [{:keys [what idx c needs]} facts info]
  (doseq [need (sort-by pr-str needs)]
    (when-not (proven? need c facts info)
      (let [shown (get (:sources info) c c)]
        (if (gensym? shown)
          (fail! what " does not descend: it walks an expression writ does not "
                 "know is finite; walk a name with a type such as (List T), "
                 "a lazy seq may never run out")
          (fail! what " does not descend: argument "
                 (inc idx) " shrinks `" (display shown) "` without a guard; "
                 (need-text need shown)))))))

(defn check-descent!
  "Bend's descent law at one self-call or recur: the arguments before the
  shrinking one pass their columns unchanged (with exact origins), and the
  shrinking one is a strict subterm of its own column under a guard proving
  the shrink."
  [{:keys [nm args names facts info outer what where]}]
  (let [what (or what (str "recursive call to `" nm "`"))
        where (or where "parameters")
        outer (or outer #{})
        stop (set names)
        os (mapv #(origin % info stop) args)
        climb-ctx {:names names :args args :os os :facts facts :info info :outer outer}
        climbs-at (mapv #(climbs? climb-ctx %) (range (count args)))
        own? (fn [i] (let [o (nth os i)] (and o (= (:col o) (nth names i nil)))))
        smaller (fn [i] (or (literal-smaller? (nth args i) (nth names i nil) facts)
                            (and (own? i) (:strict? (nth os i)))
                            (some? (nth climbs-at i))))
        idx (first (filter smaller (range (count args))))]
    (when (nil? idx)
      (fail! what " does not descend: no argument is a "
             "structurally smaller part of its own parameter (destructure it, "
             "or use dec/rest/next of it under a test)"))
    (dotimes [i idx]
      (when-not (unchanged-origin? (nth os i) (nth names i nil))
        (fail! what " does not descend: argument " (inc i)
               " before the shrinking one must be passed unchanged; put `"
               (display (nth names idx)) "` first in the " where)))
    (let [climb-refs (nth climbs-at idx)]
      (when-not (or (literal-smaller? (nth args idx) (nth names idx) facts) climb-refs)
        (check-needs! {:what what :idx idx :c (nth names idx) :needs (:needs (nth os idx))}
                      facts info))
      (when-let [cs (:nat-calls info)]
        (swap! cs conj {:what what :names names :args args :os os :outer outer :idx idx
                        :col (nth names idx) :climb-refs climb-refs :facts facts})))))

(defn- finite-type?
  "Whether a value of type t is a finite collection.  A record's fields
  are finite too: (vals (:lots stock))."
  [tenv t]
  (and (some? t)
       (or (= 'String t)
           (and (seq? t) (contains? '#{List Vec Set Map Tuple Opt} (first t)))
           (and (map? t) (seq t))
           (and (symbol? t) (contains? tenv t) (not (:tvar (get tenv t))))
           (and (seq? t) (contains? tenv (first t))))))

(defn- note-let!
  "Record a let's bindings in the term-info atoms in st. Let aliases are not
  pre-seeded into :nat/:int/:finite so fixpoint checks revalidate them dynamically."
  [{:keys [binds]} n]
  (doseq [[b init] (:bindings n)]
    (swap! binds assoc b init)))

(defn- loop-source
  "The name a macro's loop binder walks, seen through (seq x) or (vec x)."
  [init bound]
  (let [x (if (and (= :invoke (:op init)) (= 1 (count (:args init)))
                   (contains? '#{seq vec} (core-head init {:bound bound})))
            (first (:args init))
            init)]
    (when (ref? x) (:name x))))

(defn- note-loop!
  "Record a loop's bindings in the term-info atoms in st."
  [{:keys [binds loops loop-inits sources nat int finite deep-finites bound const-nats const-ints]} n tenv]
  (doseq [[b init] (:bindings n)
          :let [cur {:binds @binds :loops @loops :bound bound
                     :int @int :nat @nat :deep-finites @deep-finites
                     :const-nats const-nats :const-ints const-ints}]]
    (swap! loops conj b)
    (swap! loop-inits assoc b init)
    (when (gensym? b)
      (when-let [src (loop-source init bound)] (swap! sources assoc b src)))
    (when (or (= 'Nat (ty/binder-type b tenv))
              (nat-expr? init #{} cur @nat))
      (swap! nat conj b)
      (swap! int conj b))
    (when (or (contains? '#{Int Nat} (ty/binder-type b tenv))
              (int-expr? init #{} cur @int))
      (swap! int conj b))
    (when (or (finite-type? tenv (ty/binder-type b tenv))
              (deep-finite-expr? init #{} cur @deep-finites))
      (swap! deep-finites conj b))
    (when (or (finite-type? tenv (ty/binder-type b tenv))
              (finite-expr? init #{} cur @finite))
      (swap! finite conj b))))

(defn- walk-term-info!
  "Walk ast to populate the mutable term-info collector st."
  [st ast tenv]
  (walk-ast ast
    (fn [n]
      (case (:op n)
        :let (note-let! st n)
        :loop (note-loop! st n tenv)
        :fn (do (when (:name n) (swap! (:fn-binders st) conj (qname-of (:name n))))
                (swap! (:fn-binders st) into (comp (remove nil?) (map qname-of)) (:params n)))
        :invoke (when (and (= :fn (:op (:fn n)))
                           (let [ps (:params (:fn n))]
                             (and (every? symbol? ps) (not (some #{'&} ps))
                                  (= (count ps) (count (:args n))))))
                  (note-loop! st {:bindings (mapv vector (:params (:fn n)) (:args n))} tenv))
        nil))))

(defn term-info
  "What origin tracing needs about a body: let binders -> init, loop binder
  names (opaque), every name a projection could be shadowed by, the
  columns known to be Nat/Int, unshadowed top-level constant defs, and
  those known to be finite collections."
  [params ast shadow {:keys [tenv const-nats const-ints const-defs]}]
  (let [tenv (or tenv {})
        param-set (into #{} (comp (remove nil?) (map qname-of)) params)
        bound (into (set shadow) param-set)
        nats (into #{} (comp (filter #(= 'Nat (ty/binder-type % tenv))) (map qname-of)) params)
        ints (into nats (comp (filter #(= 'Int (ty/binder-type % tenv))) (map qname-of)) params)
        typed-finites (into #{} (comp (filter #(finite-type? tenv (ty/binder-type % tenv)))
                                      (map qname-of)) params)
        st {:binds (atom {}) :loops (atom #{}) :loop-inits (atom {}) :fn-binders (atom #{})
            :sources (atom {}) :nat (atom nats) :int (atom ints) :bound bound
            :deep-finites (atom typed-finites)
            :const-nats (reduce disj (or const-nats #{}) param-set)
            :const-ints (reduce disj (or const-ints #{}) param-set)
            :finite (atom typed-finites)}]
    (walk-term-info! st ast tenv)
    (let [local-binders (into param-set (concat (keys @(:binds st)) @(:loops st) @(:fn-binders st)))
          unshadowed #(reduce disj (or % #{}) local-binders)]
      {:binds @(:binds st) :loops @(:loops st) :loop-inits @(:loop-inits st)
       :sources @(:sources st)
       :param-types (into {} (map (fn [p] [(qname-of p) (ty/binder-type p tenv)]) (remove #{'&} params)))
       :nat @(:nat st) :int @(:int st) :finite @(:finite st)
       :deep-finites @(:deep-finites st)
       :const-nats (unshadowed const-nats)
       :const-ints (unshadowed const-ints)
       :const-defs (unshadowed (into (or const-defs #{}) (concat const-nats const-ints)))
       :bound bound})))
