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

(defn- num-need? [need] (and (vector? need) (= :num (first need))))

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

(defn- if-origin
  "Destructure's map coercion and a match's tag read branch on the
  value's shape; both branches must agree on the column."
  [t info stop]
  (let [a (origin (:then t) info stop)
        b (origin (:else t) info stop)
        coercion? (contains? '#{seq? vector? map?} (core-head (:test t) info))]
    (cond
      (and a b (= (:col a) (:col b)) (= (:net a 0) (:net b 0)))
      (let [pa (:path a) pb (:path b)
            common (vec (map first (take-while (fn [[x y]] (= x y)) (map vector pa pb))))]
        {:col (:col a) :net (:net a 0) :strict? (and (:strict? a) (:strict? b))
         :needs (into (:needs a) (:needs b)) :path common
         :exact? (and (:exact? a) (:exact? b) (= pa pb))
         :rebuilt? (or (:rebuilt? a) (:rebuilt? b))})
      (and coercion? (or a b) (not (and a b)))
      (assoc (or a b) :strict? false :needs #{} :net 0)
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
    :dec (when (numeric-only? o)
           (let [k (:net o 0)]
             (assoc o :net (inc k) :strict? true
                    :needs (conj (:needs o) [:num k]))))
    :sub (when (numeric-only? o)
           (let [k (:net o 0) d (second step)]
             (assoc o :net (+ k d) :strict? true
                    :needs (into (:needs o) (for [j (range d)] [:num (+ k j)])))))
    ;; inc undoes a dec; back at (or past) the column is not smaller
    :inc (when (and (numeric-only? o) (pos? (:net o 0)))
           (let [k (dec (:net o 0))]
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

(defn- place-of
  "The place a fact about `o`'s value is about: its column, or [c path]."
  [o]
  (when (and o (not (:rebuilt? o)))
    (if (empty? (:path o)) (:col o) [(:col o) (:path o)])))

(declare test-facts*)

(defn- bound-refs
  "The names an integer bound is made of, or nil when e is not one: a name
  known to hold a Nat or a count, or (count x) of a name.  A counter that
  climbs to it stops once the names hold still."
  [e info]
  (cond
    (ref? e) (let [n (:name e)
                   init (get (:binds info) n)]
               (when (or (contains? (:nat info) n)
                         (and init (= 'count (core-head init info))))
                 #{n}))
    (and (= 'count (core-head e info)) (= 1 (count (:args e))) (ref? (first (:args e))))
    #{(:name (first (:args e)))}
    :else nil))

(defn- below-facts
  "#{[:below c refs]} when x is column c itself and y an integer bound made
  of refs: x < y or x <= y, so c climbing by one runs out."
  [x y info stop]
  (let [o (origin x info stop)
        refs (bound-refs y info)]
    (if (and o refs (numeric-only? o) (zero? (:net o 0)) (not (:strict? o)) (empty? (:path o)))
      #{[:below (:col o) refs]}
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
  "[c k] when e is column c minus k, a numeric value; else nil."
  [e info stop]
  (let [o (origin e info stop)]
    (when (and o (numeric-only? o)) [(:col o) (:net o 0)])))

(defn- num-fact [f e info stop]
  (if-let [[c k] (num-place e info stop)] #{[f c k]} #{}))

(defn- one-fact [f c] (if c #{[f c]} #{}))

(defn- col-of [e info stop] (place-of (origin e info stop)))

(defn- at-least
  "e >= m: column c is at least (+ k m), so c minus j is positive for
  every j below (+ k m)."
  [e m info stop]
  (if-let [[c k] (when (pos? m) (num-place e info stop))]
    #{[:at-least c (+ k m)]}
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
      (integer? v) [(into (one-fact :nonnil (col-of e info stop))
                          (if-let [[c k] (num-place e info stop)]
                            (if (zero? k) #{[:eq c v]} #{})
                            #{}))
                    #{}]
      (some? v) [(one-fact :nonnil (col-of e info stop)) #{}]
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
                ka [(at-least b (inc ka) info stop) #{}]
                :else no-facts)
        > (cond kb [(at-least a (inc kb) info stop) #{}]
                ka [#{} (at-least b ka info stop)]
                :else no-facts)
        <= (cond kb [#{} (at-least a (inc kb) info stop)]
                 ka [(at-least b ka info stop) #{}]
                 :else no-facts)
        >= (cond kb [(at-least a kb info stop) #{}]
                 ka [#{} (at-least b (inc ka) info stop)]
                 :else no-facts)))))

(defn- test-facts*
  "test-facts for a test that is not an and, an or or a comparison's bound."
  [test info stop]
  (let [col (fn [e] (col-of e info stop))
        h (core-head test info)
        [a b] (:args test)]
    (case h
      zero? [#{} (num-fact :nonzero a info stop)]
      pos? [(num-fact :pos a info stop) #{}]
      (= ==) (eq-facts a b info stop)
      (< > <= >=) (literal-bound-facts h test info stop)
      (seq not-empty) [(one-fact :nonempty (col a)) #{}]
      empty? [#{} (one-fact :nonempty (col a))]
      nil? [#{} (one-fact :nonnil (col a))]
      (some? coll? map? vector? seq? sequential? list? set? string? contains?)
      [(one-fact :nonnil (col a)) #{}]
      not (let [[t e] (test-facts a info stop)] [e t])
      ;; any other test: a truthy value is non-nil
      (if (or (ref? test) (origin test info stop))
        [(one-fact :nonnil (col test)) #{}]
        no-facts))))

(defn case-clause-facts
  "Facts a `case` clause proves: when its test constants are all non-nil,
  the scrutinee is non-nil there, and so is every place above it -- (first
  nil) is nil."
  [ast clause info stop]
  (let [test (:test clause)
        consts (if (seq? test) test [test])
        place (place-of (origin (:scrut ast) info stop))]
    (if (and place (seq consts) (every? some? consts))
      #{[:nonnil place]}
      #{})))

(defn- split-place [place] (if (vector? place) place [place []]))

(defn- prefix? [p q]
  (and (<= (count p) (count q)) (= (seq p) (seq (take (count p) q)))))

(defn- place-proven?
  "A fact of one of `kinds` at the place [c p], or any fact strictly below
  it: whatever is below a nil or empty place is nil or empty too."
  [kinds c p facts]
  (some (fn [[k place]]
          (when (contains? #{:nonnil :nonempty} k)
            (let [[fc fp] (split-place place)]
              (and (= fc c) (prefix? p fp)
                   (or (> (count fp) (count p)) (contains? kinds k))))))
        facts))

(defn- proven? [need c facts info]
  (if (num-need? need)
    (let [k (second need)]
      (or (contains? facts [:pos c k])
          (some (fn [[kind fc bound]]
                  (and (= :at-least kind) (= c fc) (< k bound)))
                facts)
          (when (and (contains? (:nat info) c) (contains? facts [:nonzero c k]))
            (when-let [u (:nat-used info)] (swap! u conj c))
            true)))
    (let [[p need] (if (vector? need) [(second need) (nth need 2)] [[] need])]
      (case need
        :empty (place-proven? #{:nonempty} c p facts)
        :nil (place-proven? #{:nonnil :nonempty} c p facts)
        ;; below the column, only reads that keep a collection finite
        :finite (and (contains? (:finite info) c)
                     (every? #(contains? finite-reads (first %)) p))))))

(declare nat-expr?)

(defn- nat-invoke? [t facts info nats]
  (let [h (core-head t info)
        args (:args t)]
    (case h
      count (= 1 (count args))
      inc (and (= 1 (count args)) (nat-expr? (first args) facts info nats))
      (+ * min max) (and (seq args) (every? #(nat-expr? % facts info nats) args))
      (dec -) (when-let [o (origin t info nats)]
                (and (numeric-only? o)
                     (contains? nats (:col o))
                     (let [pinfo (assoc (dissoc info :nat-used) :nat nats)]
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
                     (when-let [init (and (not (contains? (:loops info) n))
                                          (get (:binds info) n))]
                       (nat-expr? init facts info nats))))
      (= :invoke (:op t)) (nat-invoke? t facts info nats)
      (= :if (:op t))
      (let [[ft fe] (test-facts (:test t) info nats)]
        (and (nat-expr? (:then t) (into facts ft) info nats)
             (nat-expr? (:else t) (into facts fe) info nats)))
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

(defn check-nat-preservation!
  "Every column whose Nat type was relied on for a zero-test descent must
  stay nonnegative across every loop init and every recursive call or recur."
  [info]
  (let [used (some-> (:nat-used info) deref)]
    (when (seq used)
      (let [good (preserved-nats info)]
        (doseq [c (sort-by str used)]
          (when-not (contains? good c)
            (fail! "recursive call does not preserve Nat `" (display c)
                   "`, which another call relies on with a zero test")))))))

(declare check-descent!)

(defn strict-descent
  "Returns :nat if arg descends at param i relying on Nat, :plain if it
  descends without Nat, or nil if it does not descend."
  [nm params arg i facts info]
  (let [used (atom #{})
        dinfo (assoc (dissoc info :nat-calls) :nat-used used)
        args (assoc (mapv (fn [p] {:op :ref :name p}) params) i arg)]
    (when (try (check-descent! nm args (mapv qname-of params) facts dinfo) true
               (catch clojure.lang.ExceptionInfo _ false))
      (if (contains? @used (qname-of (nth params i))) :nat :plain))))

(defn- group-good-nats
  "Greatest fixpoint of #{[fn-name param-idx]} that stay nonnegative across
  all calls in es."
  [fn-infos es]
  (let [init (into #{} (for [[m {:keys [params info]}] fn-infos
                             [i p] (map-indexed vector params)
                             :when (contains? (:nat info) p)]
                         [m i]))]
    (loop [nats init]
      (let [bad (into #{}
                      (for [{:keys [from to from-params args facts info]} es
                            :let [dropped (keep-indexed #(when-not (contains? nats [from %1]) %2) from-params)
                                  local-nats (preserved-nats (update info :nat #(reduce disj % dropped)))]
                            [j a] (map-indexed vector args)
                            :when (and (contains? nats [to j])
                                       (not (nat-expr? a facts info local-nats)))]
                        [to j]))]
        (if (empty? bad) nats (recur (reduce disj nats bad)))))))

(defn check-group-nats!
  "Compute the greatest fixpoint of #{[fn-name param-idx]} preserved as Nat
  across all calls in es, verify each member's own zero-test descents under
  that restriction, and return the preserved set."
  [es]
  (let [fn-infos (into {} (map (fn [e] [(:from e) {:params (:from-params e) :info (:info e)}])) es)
        good-nats (group-good-nats fn-infos es)]
    (doseq [[m {:keys [params info]}] fn-infos
            :let [dropped (keep-indexed #(when-not (contains? good-nats [m %1]) %2) params)]]
      (check-nat-preservation! (update info :nat #(reduce disj % dropped))))
    good-nats))

(defn group-call-entry
  "Build a *group-calls* entry for a call from `self` to `callee`."
  [self callee params args facts info]
  (let [entries (for [i (range (count params)), j (range (count args))
                      :let [a (nth args j), p (nth params i)
                            k (if (and (ref? a) (= (qname-of (:name a)) (qname-of p)))
                                :equal
                                (strict-descent self params a i facts info))]
                      :when k]
                  [[i j] k])]
    {:from (qname-of self) :to callee
     :from-params (mapv qname-of params) :args args :facts facts :info info
     :strict-nat (into #{} (keep (fn [[ij k]] (when (= :nat k) ij))) entries)
     :matrix (into {} (map (fn [[ij k]] [ij (if (= :equal k) :equal :strict)])) entries)}))

(defn- acyclic?
  "Has the graph of edges [from to] no cycle?"
  [edges]
  (let [succ (reduce (fn [m [a b]] (update m a (fnil conj #{}) b)) {} edges)]
    (letfn [(cyclic-from? [n path]
              (or (contains? path n)
                  (some #(cyclic-from? % (conj path n)) (get succ n))))]
      (not-any? #(cyclic-from? % #{}) (keys succ)))))

(defn group-terminates?
  "Whether a mutually recursive group `members` with calls `es` and parameter
  counts `nparams` admits a valid choice of one parameter per member."
  [members es nparams]
  (let [good-nats (check-group-nats! es)
        space (reduce * 1 (map #(nparams % 0) members))
        choices (reduce (fn [acc m] (for [c acc, i (range (nparams m 0))] (assoc c m i)))
                        [{}] members)
        ok? (fn [d]
              (and (every? (fn [{:keys [from to matrix strict-nat]}]
                             (let [ij [(d from) (d to)]]
                               (and (contains? matrix ij)
                                    (or (not (contains? strict-nat ij))
                                        (contains? good-nats [from (d from)])))))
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
          v (if (zero? k) (str "`" c "`") (str "`" c "` minus " k))]
      (str "`" c "` must first be tested so that " v " is positive (a `pos?` "
           "test), or nonzero (a `zero?` test) when `" c "` is a Nat"))
    (let [[p need] (if (vector? need) [(second need) (nth need 2)] [[] need])
          c (pr-str (place-text c p))]
      (case need
        :empty (str "`" c "` must first be tested non-empty (a `seq` or `empty?` test)")
        :nil (str "`" c "` must first be tested non-nil (a truthiness, `some?` or `seq` test)")
        :finite (str "`" c "` must be a finite collection: give it the type (List T), "
                     "(Vec T), (Set T), (Map K V) or a datatype -- with `ann` in a "
                     "spec, or an annotation -- a lazy seq may never run out")))))

(defn- passed-unchanged?
  "Whether the argument in name n's slot passes n itself, or n is no slot
  of this call."
  [names os n]
  (let [j (.indexOf ^java.util.List names n)]
    (or (neg? j)
        (let [o (nth os j nil)]
          (and o (= n (:col o)) (not (:strict? o)) (zero? (:net o 0))
               (empty? (:path o)))))))

(defn- climbs?
  "(inc c) under c < bound, the bound's names held still: bound minus c
  shrinks, and c, a Nat, is an integer, so it runs out."
  [names args os facts info i]
  (let [c (nth names i nil)
        [step x] (shrink-step (nth args i) info)]
    (and c (= :inc step) (ref? x) (= c (:name x)) (contains? (:nat info) c)
         (some (fn [[k fc refs]]
                 (and (= :below k) (= c fc) (every? #(passed-unchanged? names os %) refs)))
               facts))))

(defn- check-needs!
  "Every need of the shrinking argument at idx must be proven by a guard."
  [what idx c needs facts info]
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
  shrinking one pass their columns unchanged, and the shrinking one is a
  strict subterm of its own column under a guard proving the shrink."
  [nm args names facts info & [what where]]
  (let [what (or what (str "recursive call to `" nm "`"))
        where (or where "parameters")
        stop (set names)
        os (mapv #(origin % info stop) args)
        own? (fn [i] (let [o (nth os i)] (and o (= (:col o) (nth names i nil)))))
        climbs-at? (fn [i] (climbs? names args os facts info i))
        smaller (fn [i] (or (literal-smaller? (nth args i) (nth names i nil) facts)
                            (and (own? i) (:strict? (nth os i)))
                            (climbs-at? i)))
        idx (first (filter smaller (range (count args))))]
    (when (nil? idx)
      (fail! what " does not descend: no argument is a "
             "structurally smaller part of its own parameter (destructure it, "
             "or use dec/rest/next of it under a test)"))
    (dotimes [i idx]
      (when-not (and (own? i) (not (:strict? (nth os i))))
        (fail! what " does not descend: argument " (inc i)
               " before the shrinking one must be passed unchanged; put `"
               (display (nth names idx)) "` first in the " where)))
    (when-not (or (literal-smaller? (nth args idx) (nth names idx) facts) (climbs-at? idx))
      (check-needs! what idx (nth names idx) (:needs (nth os idx)) facts info))
    (when-let [cs (:nat-calls info)]
      (swap! cs conj {:what what :names names :args args :idx idx :facts facts}))))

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

(defn- finite-copy?
  "A copy of a finite collection (a name in s), or what a collection fn
  makes of one, is finite: (rest xs), (drop 2 xs), (filter p xs), ..."
  [init s]
  (let [h (when (= :invoke (:op init)) (core-head init {:bound #{}}))
        args (:args init)
        coll (case h
               (seq vec rest next nnext butlast pop distinct reverse vals keys)
               (when (= 1 (count args)) (first args))
               (drop filter remove keep take-while drop-while sort sort-by)
               (when (<= 1 (count args)) (last args))
               ;; a part of a value: every value of a type is
               ;; finite, only code makes an endless seq
               (get get-in) (first args)
               map (when (<= 2 (count args)) (some #(when (finite-copy? % s) %) (rest args)))
               (nthrest nthnext subvec) (first args)
               nil)]
    (cond
      coll (finite-copy? coll s)
      ;; a collection the code writes out
      (contains? #{:vec :set :map} (:op init)) true
      (coll? (lit-val init)) true
      ;; (:lots stock), a field of a finite value
      (and (= :invoke (:op init)) (keyword? (lit-val (:fn init))) (= 1 (count args)))
      (finite-copy? (first args) s)
      (ref? init) (contains? s (qname-of (:name init)))
      :else false)))

(defn- nat-init?
  "Whether binder b, bound to init, holds a Nat: by its type, a
  nonnegative literal or a copy of a known Nat."
  [b init tenv nat]
  (or (= 'Nat (ty/binder-type b tenv))
      (let [v (lit-val init)] (and (integer? v) (>= v 0)))
      (and (ref? init) (contains? nat (qname-of (:name init))))))

(defn- note-let!
  "Record a let's bindings in the term-info atoms in st."
  [{:keys [binds nat finite]} n tenv]
  (doseq [[b init] (:bindings n)]
    (swap! binds assoc b init)
    ;; a let can't rebind, so a copy of a Nat stays one
    (when (nat-init? b init tenv @nat)
      (swap! nat conj b))
    ;; (let [lots (sort-by :expires (vals m))] (loop [lots lots] ...))
    (when (finite-copy? init @finite)
      (swap! finite conj (qname-of b)))))

(defn- loop-source
  "The name a macro's loop binder walks, seen through (seq x) or (vec x)."
  [init]
  (let [x (if (and (= :invoke (:op init)) (= 1 (count (:args init)))
                   (contains? '#{seq vec} (core-head init {:bound #{}})))
            (first (:args init))
            init)]
    (when (ref? x) (:name x))))

(defn- note-loop!
  "Record a loop's bindings in the term-info atoms in st."
  [{:keys [loops loop-inits sources nat finite]} n tenv]
  (doseq [[b init] (:bindings n)]
    (swap! loops conj b)
    (swap! loop-inits assoc b init)
    (when (gensym? b)
      (when-let [src (loop-source init)] (swap! sources assoc b src)))
    (when (or (nat-init? b init tenv @nat)
              (= 'count (core-head init {:bound #{}})))
      (swap! nat conj b))
    (when (or (finite-type? tenv (ty/binder-type b tenv))
              (finite-copy? init @finite))
      (swap! finite conj b))))

(defn term-info
  "What origin tracing needs about a body: let binders -> init, loop binder
  names (opaque), every name a projection could be shadowed by, the
  columns known to be Nat, and those known to be finite collections."
  [params ast shadow tenv]
  (let [tenv (or tenv {})
        st {:binds (atom {})
            :loops (atom #{})
            :loop-inits (atom {})
            :sources (atom {})
            :nat (atom (into #{} (comp (filter #(= 'Nat (ty/binder-type % tenv)))
                                       (map qname-of))
                             params))
            :finite (atom (into #{} (comp (filter #(finite-type? tenv (ty/binder-type % tenv)))
                                          (map qname-of))
                                params))}]
    (walk-ast ast
      (fn [n]
        (case (:op n)
          :let (note-let! st n tenv)
          :loop (note-loop! st n tenv)
          nil)))
    {:binds @(:binds st)
     :loops @(:loops st)
     :loop-inits @(:loop-inits st)
     :sources @(:sources st)
     :param-types (into {} (map (fn [p] [(qname-of p) (ty/binder-type p tenv)])
                                (remove #{'&} params)))
     :nat @(:nat st)
     :finite @(:finite st)
     :bound (into (set shadow) (comp (remove nil?) (map qname-of)) params)}))
