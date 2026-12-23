(ns writ.prove.symbolic.coll
  "Equality of symbolic values, lookups in maps, and the views quantified
  tests walk over a map of unknown size or a vector of unknown length.

  These reach back into one another: a lookup compares keys, and comparing
  two maps looks keys up, so they are one namespace."
  (:require [writ.prove.symbolic.value :refer [alts code! conj-all conj-f contribution define!
                                               flat fold fresh! fresh-like give-up! guarded
                                               guarded-elems key-terms lift lift2 lit-value
                                               max-gen merge-values named! offset on-path one
                                               one-if plain-type pruned ranks rebuild
                                               seq-count seq-elem seq-nth seq-of seq-slice-has
                                               shape substitute template truth uf! union-of
                                               unknown! unknown-value view-base view-sig
                                               witness-key index-base *same* ident self-equal? own-entry unmark]]))

(declare sets-equal* equal map-equal amap-equal seq-equal view-equal run-steps apply-fn map-without*)

(defn- eq-unknown!
  "A boolean the solver may choose for the equality of a and b.  It is
  the same answer each time the same two values are compared only when
  each is = to itself (self-equal?): of a value that holds a map rebuilt
  from a record's other entries, whether two of them are = turns on
  whether they are one object, which the value does not say.  Under
  writ.spec/same it is its own question, not ='s."
  [st a b]
  (if (and (self-equal? a) (self-equal? b))
    (unknown! st (if *same* 'writ.prove.term/same '=) [a b] :bool)
    (fresh! st :bool)))

(defn- same-equal
  "The formula for (= x y), or (same x y) under writ.spec/same: true when
  they are one symbolic value that is = to itself."
  [st x y]
  (if (and (= x y) (self-equal? x)) true (truth (lift2 st (fn [p q] {:bool (equal st p q)}) x y))))

(defn with-same
  "Fn f, run under the comparison (= or writ.spec/same) in force now,
  whenever it is run: a fact stated later, at an index the formula reads,
  is of the comparison that made it."
  [f]
  (let [m *same*]
    (fn [& xs] (binding [*same* m] (apply f xs)))))

(defn as-=
  "Run f comparing with =: a set's membership, and a map's keys, are by =
  whatever compares the set or the map (writ.spec/same compares sets with
  =, and a key is looked up by =)."
  [f]
  (binding [*same* false] (f)))

(defn member-of
  "The formula for 'x is one of these guarded elements'."
  [st elems x]
  (as-= #(into [:or false] (for [[g v] elems] (conj-f g (truth (lift2 st (fn [p q] {:bool (equal st p q)}) x v)))))))

(defn finite-set
  "A set of guarded elements; distinct when it is a set, not a seq drawn
  from one, so equal elements count once."
  [st elems distinct]
  {:set {:mem (fn [x] (member-of st elems x))
         :elems (vec elems)
         :distinct distinct
         :elem (second (first elems))}})

(defn clj-set
  "Set value v as a Clojure set, which set? is true of: a :set value is
  otherwise a seq drawn from one (a range, a filter, a map's keys)."
  [v]
  (assoc-in v [:set :clj-set] true))

(defn ordered
  "A seq of guarded elements es, in order: each element there when its
  guard holds.  It compares with a seq as a seq does."
  [st es]
  (assoc-in (finite-set st es false) [:set :ordered] true))

(defn- elems-equal
  "The formula for (= x y) of two elements: true when they are one
  symbolic value."
  [st x y]
  (same-equal st x y))

(defn- ordered-equal
  "A filtered seq and a seq, or two filtered seqs: equal when as many are
  kept and the kept ones agree place by place."
  [st a b]
  (let [as (guarded-elems a) bs (guarded-elems b)
        ra (ranks as) rb (ranks bs)
        n (fn [es] (into [:+ 0] (map (comp one-if first) es)))]
    (reduce conj-f [:= (n as) (n bs)]
            (for [i (range (count as)) j (range (count bs))]
              [:or [:not (conj-f (conj-f (first (nth as i)) (first (nth bs j))) [:= (nth ra i) (nth rb j)])]
               (elems-equal st (second (nth as i)) (second (nth bs j)))]))))

(defn- finite-sets-equal
  "Two sets of known elements es and fs, as [guard v], are equal when each
  holds every element of the other."
  [st es fs]
  (reduce conj-f true
          (concat (for [[g e] es] [:or [:not g] (member-of st fs e)])
                  (for [[g f] fs] [:or [:not g] (member-of st es f)]))))

(defn- named-key?
  "Is element value e one of the literal keys of ks, as [guard key]?"
  [e ks]
  (and (contains? e :const) (integer? (:const e))
       (some (fn [[_ k]] (and (= (:const e) (:const k)) (= (:ctype e) (:ctype k)))) ks)))

(defn- closed-equal
  "Set of known elements es equal to the keys of a record's value, s (its
  named keys :closed-elems, and others unless :closed holds): equal to its
  named keys and holding no others.  When every element of es is a key it
  names, a key it does not name is in it and not in es, so they are equal
  exactly then; else, where it holds others, a boolean the solver may
  choose."
  [st a b es s]
  (let [e (finite-sets-equal st es (:closed-elems s))
        n (:closed s)]
    (if (every? (fn [[_ x]] (named-key? x (:closed-elems s))) es)
      (conj-f n e)
      [:or (conj-f n e) [:and [:not n] (eq-unknown! st a b)]])))

(defn- sets-equal
  "Two sets are equal when each holds every element of the other: of two
  of known elements, element by element; of the keys of a record's value,
  as closed-equal says; otherwise when an element the solver may choose
  freely is in both or in neither, and each known element of one is in
  the other.  That last is implied by the sets being equal, so it holds
  wherever they are, and without it a model of two sets equal at one
  element is no model of their being equal: a counterexample would read
  a set of known elements as any set.  A set is never equal to a seq
  drawn from one, and two seqs of an order not known are not compared."
  [st a b]
  (as-= #(sets-equal* st a b)))

(defn- sets-equal*
  [st a b]
  (let [sa (:set a) sb (:set b)
        tmpl (or (:elem sa) (:elem sb))]
    (cond
      (not= (boolean (:clj-set sa)) (boolean (:clj-set sb))) false
      (not (or (:clj-set sa) (and (:interval sa) (:interval sb))))
      (give-up! "comparing two seqs of an order not known")
      (and (:elems sa) (contains? sb :closed-elems)) (closed-equal st a b (:elems sa) sb)
      (and (:elems sb) (contains? sa :closed-elems)) (closed-equal st b a (:elems sb) sa)
      (and (:elems sa) (:elems sb)) (finite-sets-equal st (:elems sa) (:elems sb))
      (nil? tmpl) true
      :else (let [x (fresh-like st tmpl)
                  holds-all (fn [es s] (for [[g e] es] [:or [:not g] ((:mem s) e)]))]
              (reduce conj-f [:iff ((:mem sa) x) ((:mem sb) x)]
                      (concat (holds-all (:elems sa) sb) (holds-all (:elems sb) sa)))))))

(defn- equal-same
  "The formula for (= a b) of two values of one shape sa."
  [st a b sa]
  (cond
    (= :opaque sa) [:= (:opaque a) (:opaque b)]
    ;; two literals compare now, so an if on them runs only its branch
    (and (= :int sa) (integer? (fold (:int a))) (integer? (fold (:int b))))
    (= (fold (:int a)) (fold (:int b)))
    (and (contains? a :const) (integer? (:const a)) (integer? (:const b))) (= (:const a) (:const b))
    ;; a keyword is never a symbol, whatever codes the solver picks
    (and (contains? a :const) (:ctype a) (:ctype b) (not= (:ctype a) (:ctype b))) false
    (= :int sa) [:= (:int a) (:int b)]
    (contains? a :const) [:= (:const a) (:const b)]
    (= :bool sa) [:iff (:bool a) (:bool b)]
    (= :nil sa) true
    (= :set sa) (sets-equal st a b)
    (= :fn sa) (give-up! "equality of fns")
    :else (reduce conj-f true (map #(elems-equal st %1 %2) (:vec a) (:vec b)))))

(defn- opaque-and-coll?
  "Is one of a and b, of shapes sa and sb, opaque and the other a
  collection?  An opaque value is none of int, constant, bool or nil, but
  it may be a collection, so only against those is it known to differ."
  [a b sa sb]
  (and (not= sa sb) (or (= :opaque sa) (= :opaque sb))
       (let [other (if (= :opaque sa) b a)]
         (not (or (contains? other :int) (contains? other :const)
                  (contains? other :bool) (:nil other))))))

(defn- equal-seqs
  "The formula for (= a b) of two values neither a map nor a vector of
  unknown length."
  [st a b sa sb]
  (cond
    (and (or (:ordered (:set a)) (:ordered (:set b))) (guarded-elems a) (guarded-elems b))
    (ordered-equal st a b)
    ;; a seq whose order the model does not know, such as a map's vals,
    ;; against a seq: outside
    (or (and (:set a) (not (:distinct (:set a))) (:vec b))
        (and (:set b) (not (:distinct (:set b))) (:vec a)))
    (give-up! "comparing a seq of unknown order with a seq")
    (opaque-and-coll? a b sa sb)
    (give-up! "comparing a value of type Any with a collection")
    (not= sa sb) false
    :else (equal-same st a b sa)))

(defn- amap-and-other?
  "Is one of a and b a map of unknown size and the other a map of known
  keys, or a value of type Any: which keys it holds is not known."
  [a b]
  (or (and (:amap a) (or (:map b) (contains? b :opaque)))
      (and (:amap b) (or (:map a) (contains? a :opaque)))))

(defn- equal-maps
  "The formula for (= a b) of two values neither a view nor a vector of
  unknown length."
  [st a b sa sb]
  (cond
    (and (:amap a) (:amap b)) (amap-equal st a b)
    (amap-and-other? a b)
    (give-up! "comparing a map of unknown size with another kind of map")
    (or (:amap a) (:amap b)) false
    ;; maps are equal by their entries, whatever the entries' order or
    ;; how each was built, so shape says nothing between two of them
    (and (:map a) (:map b)) (map-equal st a b)
    (or (and (:map a) (contains? b :opaque)) (and (:map b) (contains? a :opaque)))
    (give-up! "comparing a map with a value of type Any")
    (or (:map a) (:map b)) false
    :else (equal-seqs st a b sa sb)))

(defn- seqv-comparable?
  "Is one of a and b a vector of unknown length, and the other a sequence
  or a value of type Any?"
  [a b]
  (and (or (:seqv a) (:seqv b))
       (let [o (if (:seqv a) b a)] (or (:seqv o) (:vec o) (contains? o :opaque) (:set o)))))

(defn equal
  "The formula for (= a b)."
  [st a b]
  (let [sa (shape a) sb (shape b)]
    (cond
      (and (:view a) (:view b)) (view-equal st a b)
      (or (:view a) (:view b)) (eq-unknown! st a b)
      (seqv-comparable? a b) (seq-equal st a b)
      (or (:seqv a) (:seqv b)) false
      :else (equal-maps st a b sa sb))))

;; --- maps ---------------------------------------------------------------------------

(defn same-key
  "The formula for (= k1 k2) of two keys."
  [st k1 k2]
  (as-= #(same-equal st k1 k2)))

(defn- value-equal [st v w]
  (same-equal st v w))

(defn- map-covers
  "The formula for 'each entry m holds, n holds too'."
  [st m n]
  (reduce conj-f true
          (for [[p k v] (:map m)]
            [:or [:not p]
             (into [:or false]
                   (for [[q k2 w] (:map n)
                         :let [sk (same-key st k k2)]
                         ;; keys that differ: their values are never compared
                         :when (not (false? sk))]
                     (conj-f q (conj-f sk (value-equal st v w)))))])))

(defn- named-agree
  "What two equal maps must have in common where one or both may hold keys
  they do not name: at each key both name, the same presence and value, and
  each entry of a map that names all its keys is in the other.  A key one
  names and the other does not may be in the other's unnamed keys."
  [st a b]
  (reduce conj-f
          (conj-f (if (:rest b) true (map-covers st a b)) (if (:rest a) true (map-covers st b a)))
          (for [[p k v] (:map a), [q k2 w] (:map b) :when (= k k2)]
            (conj-f [:or [:not p] q] (conj-f [:or [:not q] p] [:or [:not p] (value-equal st v w)])))))

(defn- holds-no-others
  "The formula for 'map m holds no key but its entries' keys': always, but
  of a record's value, where it says so (:none); false where that is not
  known."
  [m]
  (cond (not (:rest m)) true
        (contains? m :none) (:none m)
        :else false))

(defn- map-equal
  "Two maps are equal when each has every entry the other has.  A record's
  value and a map that may not hold the same other keys are equal or not
  as a boolean the solver may choose, but only where they agree at the keys
  both name (named-agree): that adds models, so a formula valid over them
  holds, and where the two meet only on paths that cannot both be taken, it
  never matters."
  [st a b]
  (if (not= (:rest a) (:rest b))
    (let [u (eq-unknown! st a b)
          ;; where each holds no key it does not name (a Closed record's
          ;; value, writ.spec/closed?), its entries are all it holds
          closed (conj-f (holds-no-others a) (holds-no-others b))]
      (swap! st update :defs conj [:=> u (named-agree st a b)])
      (when-not (false? closed)
        (swap! st update :defs conj
               [:=> closed [:iff u (conj-f (map-covers st a b) (map-covers st b a))]]))
      u)
    (let [covers (conj-f (map-covers st a b) (map-covers st b a))]
      (if (or (nil? (:rest a)) *same*)
        covers
        ;; one record's other entries on both sides.  = meets the same
        ;; object first, so where both are the variable's own object they
        ;; are equal; otherwise the entries are compared, copied into a new
        ;; map, and a NaN among them is unequal to itself (writ-c7d.111):
        ;; equal where the named entries agree and the others are each =
        ;; to itself (or there are none), a boolean the solver may choose
        ;; that holds no more
        (let [ia (ident a) ib (ident b)]
          (if (and (true? ia) (true? ib))
            covers
            (let [u (fresh! st :bool)
                  refl (unknown! st 'rest-self-equal (:rest a) :bool)]
              (swap! st update :defs conj-all
                     [[:=> u covers]
                      [:=> (conj-f covers [:or (conj-f ia ib) [:or (holds-no-others a) refl]]) u]])
              u)))))))

(defn- map-lookup
  "The value of key k in map m, or dflt."
  [st m k dflt]
  (named! st m k same-key)
  (reduce (fn [acc [p k2 v]]
            (merge-values st (define! st :bool (conj-f p (same-key st k k2))) v acc))
          dflt (reverse (:map m))))

(defn- literal-key
  "What literal key value k is, or nil when it is no literal: two literal
  keys are one key when they are the same literal."
  [k]
  (cond (integer? (:const k)) [:const (:const k)]
        (integer? (:int k)) [:int (:int k)]
        (boolean? (:bool k)) [:bool (:bool k)]
        (true? (:nil k)) [:nil]))

(defn- apart?
  "Is k a literal key that record value m does not name, while every key
  it names is a literal too?  Then k is apart from each of them, and only
  m's other keys may hold it."
  [m k]
  (and (:rest m)
       (when-let [l (literal-key k)]
         (every? (fn [[_ k2 _]] (let [l2 (literal-key k2)] (and l2 (not= l l2)))) (:map m)))))

(defn- set-apart
  "Record value m with literal key k, which it does not name, taken out of
  its other keys, ready to be named: the rest is m's others but k, one
  rest for each rest and key.  Where m holds no others, it holds none of
  these; where it holds no others but k, it does too."
  [st m k]
  (let [r [:without (:rest m) (literal-key k)]]
    (cond-> (assoc m :rest r)
      (contains? m :none)
      (assoc :none (let [n (unknown! st 'none [r] :bool)]
                     (swap! st update :defs conj [:=> (:none m) n])
                     n)))))

(defn map-without
  "m with the entry for k gone, when present-if holds.  A literal key a
  record's value does not name is set apart from its other keys
  (set-apart), and named as absent."
  [st m k present-if]
  (if (and (true? present-if) (apart? m k))
    (update (set-apart st m k) :map conj [false k {:nil true}])
    (map-without* st m k present-if)))

(defn- map-without*
  [st m k present-if]
  (named! st m k same-key)
  (assoc m :map (vec (for [[p k2 v] (:map m)
                           :let [gone (conj-f present-if (same-key st k k2))]]
                       ;; a key known to be k, or known not to be, needs no definition
                       [(cond (true? gone) false
                              (false? gone) p
                              :else (define! st :bool (conj-f p [:not gone])))
                        k2 v]))))

(defn map-assoc
  "m with k -> v, when present-if holds: the old entry for k, if any, gone."
  [st m k v present-if]
  (cond
    (and (true? present-if) (apart? m k))
    (update (set-apart st m k) :map conj [true k v])
    :else (update (map-without* st m k present-if) :map conj [present-if k v])))

(defn- base-at
  "[present value] of key x in the base of map m: whether the base holds x,
  and what, with the facts that come with reading it -- an index's record
  holds its own key, a Nat key is at least 0.  Read once per key."
  [st m x]
  (let [{:keys [base kt vt index]} (:amap m)]
    (if-let [ks (key-terms st x kt)]
      (let [k [(:id base) (:args base) ks]]
        (or (get-in @st [:base-reads k])
            (let [args (into (vec (:args base)) ks)
                  present [:papp (uf! st base [] :pred (count args)) ]
                  present (into present args)
                  v (template st base [:val] vt args)
                  facts (cond-> []
                          (= 'Nat (plain-type kt)) (conj [:=> present [:<= 0 (first ks)]])
                          index (conj [:=> present (truth (lift st (fn [r] {:bool (equal st (map-lookup st r {:const (code! st index) :ctype :keyword} {:nil true}) x)}) v))]))]
              (swap! st update :defs conj-all facts)
              (swap! st #(-> % (assoc-in [:base-reads k] [present v])
                             ;; a key the map is read at: where its quantified
                             ;; facts are instantiated, unless it was read
                             ;; deep inside another instance
                             (cond-> (<= (:gen % 0) max-gen)
                               (update-in [:ground (:id base) (:args base)] (fnil conj []) x))))
              [present v])))
      [false {:nil true}])))

(defn amap-lookup
  "[present value] of key x in map m: the newest store at a key equal to x,
  else the base."
  [st m x]
  (reduce (fn [[pr v] [g k p w]]
            (let [c (define! st :bool (conj-f g (same-key st x k)))]
              [(define! st :bool [:or [:and c p] [:and [:not c] pr]])
               (merge-values st c w v)]))
          (base-at st m x)
          (:stores (:amap m))))

(defn mlookup
  "[present value] of key x in a map value: a map of unknown size, one of
  known entries, nil, or maps merged or folded over (:mmap)."
  [st m x]
  (cond
    (:amap m) (amap-lookup st m x)
    (:map m) (do (named! st m x same-key)
                 [(into [:or false] (for [[p k _] (:map m)] (conj-f p (same-key st x k))))
                  (map-lookup st m x {:nil true})])
    (:nil m) [false {:nil true}]
    ;; a map's entries that pass the view's filters
    (= :entries (:op (:mmap m)))
    (let [{:keys [a steps]} (:mmap m)
          [pa va] (mlookup st a x)
          [c _] (run-steps st steps pa {:vec [x va] :kind :vector})]
      [(define! st :bool c) va])
    ;; the keys of a map, each holding x
    (= :keys-of (:op (:mmap m)))
    (let [[pa _] (mlookup st (:a (:mmap m)) x)] [pa (:x (:mmap m))])
    (:mmap m)
    (let [{:keys [op a b f step]} (:mmap m)
          [pa va] (mlookup st a x)
          [pb vb] (mlookup st b x)
          pa (define! st :bool pa)
          pb (define! st :bool pb)]
      [(define! st :bool [:or pa pb])
       (case op
         ;; the later map's value where it holds x
         :merge (merge-values st pb vb va)
         ;; both: f of the two, on the path where both hold x
         :merge-with (merge-values st pb
                                   (merge-values st pa
                                                 (on-path st [:and pa pb] #(pruned st (fn [] (apply-fn st f [va vb]))))
                                                 vb)
                                   va)
         ;; a fold that sets each key of b once: its step there, or a's
         :fold (merge-values st pb (on-path st pb #(pruned st (fn [] (step x vb)))) va))])
    :else (give-up! "a lookup in a value that is not a map")))

(defn- amap-get [st m x dflt]
  (let [[pr v] (amap-lookup st m x)]
    (merge-values st pr v dflt)))

(defn- amap-equal
  "Two maps over one base are equal when they agree at every key either
  stores: everywhere else both are the base."
  [st a b]
  (if (not= (:base (:amap a)) (:base (:amap b)))
    ;; not one map changed: equal or not, as the solver chooses
    (eq-unknown! st a b)
  (let [ks (distinct (map second (concat (:stores (:amap a)) (:stores (:amap b)))))]
    (reduce conj-f true
            (for [k ks
                  :let [[pa va] (amap-lookup st a k)
                        [pb vb] (amap-lookup st b k)]]
              (conj-f [:iff pa pb]
                      [:or [:not pa] (same-equal st va vb)]))))))

(defn- seq-equal
  "The formula for (= a b) where one is a vector of unknown length: the
  same slice of one base with equal known elements, or a vector of known
  length element by element; else a boolean the solver chooses."
  [st a b]
  (let [sa (:seqv a) sb (:seqv b)]
    (cond
      (and sa sb (= (:base sa) (:base sb)) (= (fold (:off sa)) (fold (:off sb)))
           (= (fold (:len sa)) (fold (:len sb))) (= (count (:sfx sa)) (count (:sfx sb))))
      (reduce conj-f true (map (fn [x y] (same-equal st x y)) (:sfx sa) (:sfx sb)))
      (and (or sa sb) (:vec (if sa b a)))
      (let [s (if sa a b) xs (:vec (if sa b a)) n (count xs)]
        (reduce conj-f [:= (seq-count s) n]
                (for [i (range n)]
                  (let [[_ v] (seq-nth st s i)]
                    [:or [:not [:= (seq-count s) n]]
                     (truth (lift2 st (fn [p q] {:bool (equal st p q)}) v (nth xs i)))]))))
      ;; two vectors of unknown length: equal exactly when as long and equal
      ;; at every index.  A boolean r the solver chooses: true when they agree
      ;; at a fresh index (where they differ, if anywhere) and are as long;
      ;; and where true, as long and equal at each index the formula reads
      ;; (stated at each such index as a prefix step is), which only assumes
      ;; what r gives
      ;; met while instantiating a quantifier: only that equal vectors are as long, or
      ;; each instance's equality would read every index and make more
      (and sa sb (pos? (:gen @st 0)))
      (let [r (eq-unknown! st a b)]
        (swap! st update :defs conj [:=> r [:= (seq-count a) (seq-count b)]])
        r)
      (and sa sb)
      (let [r (eq-unknown! st a b)
            same-len [:= (seq-count a) (seq-count b)]
            agree (fn [i]
                    (let [[in-a ea] (seq-nth st a i)
                          [_ eb] (seq-nth st b i)]
                      [:or [:not in-a] (truth (lift2 st (fn [p q] {:bool (equal st p q)}) ea eb))]))
            at-witness (agree (:int (witness-key st 'Int)))]
        (swap! st #(-> %
                       (update :defs conj-all [[:=> (conj-f same-len at-witness) r] [:=> r same-len]])
                       (update :prefixes (fnil conj []) {:base index-base :fact (with-same (fn [j] [:=> r (agree j)]))})))
        r)
      :else (eq-unknown! st a b))))

(defn- view-equal
  "The formula for (= a b) of two views of one vector, filtered: equal when
  their filters agree at every element.  That is only enough, not needed,
  so the formula is a boolean b with b following from it: at a fresh index
  where the filters disagree, if they disagree anywhere -- the index the
  solver may choose."
  [st a b]
  (let [va (:view a) vb (:view b)]
    (if (and va vb (= (:src va) (:src vb)) (= :vals (:proj va) (:proj vb))
             (every? #(= :filter (first %)) (concat (:steps va) (:steps vb)))
             (:seqv (:src va)))
      (let [r (eq-unknown! st a b)
            src (:src va)
            i (witness-key st 'Int)
            e (seq-elem st src (:int i))
            keep (fn [steps] (first (run-steps st steps true e)))
            agree [:or [:not (seq-slice-has src i)] [:iff (keep (:steps va)) (keep (:steps vb))]]
            sfx-agree (reduce conj-f true (for [x (:sfx (:seqv src))]
                                            [:iff (first (run-steps st (:steps va) true x))
                                                  (first (run-steps st (:steps vb) true x))]))]
        (swap! st update :defs conj [:=> (conj-f agree sfx-agree) r])
        r)
      (eq-unknown! st a b))))

(defn run-steps
  "[c e] after the view's filters and maps, from element e present when c,
  at index idx of the view (a map-indexed step reads it)."
  ([st steps c e] (run-steps st steps c e nil))
  ([st steps c e idx]
   (reduce (fn [[c e] [kind f]]
             (case kind
               :filter [(conj-f c (truth (apply-fn st f [e]))) e]
               :map [c (apply-fn st f [e])]
               :map-indexed (if idx
                              [c (apply-fn st f [idx e])]
                              (give-up! "map-indexed where the index is not known"))))
           [c e] steps)))

(defn view-at
  "[c e]: whether the view has an element at key x -- a map's key, an index
  into a vector's base -- and the element."
  [st v x]
  (let [{:keys [src proj steps]} (:view v)]
    (cond
      (:amap src)
      (let [[pres val] (amap-lookup st src x)
            e0 (case proj :vals val :keys x :entries {:vec [x val] :kind :vector})]
        (run-steps st steps pres e0))
      ;; a range's element at key x is x, there when x is in its bounds
      (:range src)
      (let [[l h] (:range src)]
        (if (contains? x :int)
          (run-steps st steps [:and [:<= l (:int x)] [:< (:int x) h]] x {:int [:- (:int x) l]})
          (run-steps st steps false x nil)))
      :else
      (run-steps st steps (seq-slice-has src x) (seq-elem st src (:int x))
                 ;; its place in the view: from the slice's start
                 (when (contains? x :int) {:int [:- (:int x) (:off (:seqv src))]})))))

(defn- view-extra
  "[[c e] ...]: the elements a view has that no key of its base holds -- the
  known elements after a vector's slice -- after its filters and maps."
  [st v]
  (let [{:keys [src steps]} (:view v)]
    (if (:seqv src)
      (vec (map-indexed (fn [i e] (run-steps st steps true e {:int [:+ (:len (:seqv src)) i]}))
                        (:sfx (:seqv src))))
      [])))

(defn for-all!
  "The formula for 'f holds of every element of view v': a boolean with its
  failing side now, at a fresh witness key, and its holding side at each key
  the formula reads, when quantifiers are instantiated; and f at each
  element the view has that no key holds."
  [st v f]
  (let [[base kt] (view-base v)]
    ;; where a throw must be ruled out: f run at a key of its own, apart
    ;; from the witness, on the path where the view has an element there,
    ;; so what it throws on counts for every key
    (when (:total @st)
      (let [w2 (witness-key st kt)
            [c2 e2] (view-at st v w2)]
        (on-path st c2 #(guarded st (fn [e] (apply-fn st f [e])) e2))))
    (let [b (fresh! st :bool)
          w (witness-key st kt)
          ;; a range's failing key: what its body compares it with is an index
          _ (when (:range (:src (:view v))) (swap! st update :range-keys (fnil conj #{}) (:int w)))
          [c e] (view-at st v w)
          ;; evaluated before the swap below: evaluation swaps st itself
          fails (conj-f c [:not (truth (apply-fn st f [e]))])
          extra (reduce conj-f true (for [[c e] (view-extra st v)]
                                      [:or [:not c] (truth (apply-fn st f [e]))]))]
      (swap! st #(-> %
                     (update :defs conj [:=> [:not b] fails])
                     (cond-> (< (:gen % 0) max-gen) (update-in [:ground (:id base) (:args base)] (fnil conj []) w))
                     (update :quants (fnil conj []) {:b b :view v :f f :gen (:gen % 0)})))
      (conj-f b extra))))

(defn negated [st f]
  {:fn (fn [vs] {:bool [:not (truth (apply-fn st f vs))]}) :derived [:not f]})

(defn exists!
  "The formula for 'f holds of some element of view v'."
  [st v f]
  [:not (for-all! st v (negated st f))])

(defn some-in!
  "(some f v) over view v: true when f holds of some element and its
  values are booleans, or the element itself when f is a set of one; nil
  when it holds of none."
  [st v f]
  (let [ex (exists! st v f)
        one (when (and (:set f) (= 1 (count (:elems (:set f)))) (true? (ffirst (:elems (:set f)))))
              (second (first (:elems (:set f)))))]
    (cond
      (and one (or (contains? one :int) (contains? one :const)))
      (union-of st [[ex one] [[:not ex] {:nil true}]])
      ;; f at an element of no key in particular: the kind of value it gives
      (let [[_ kt] (view-base v)
            probe (apply-fn st f [(second (view-at st v (witness-key st kt)))])]
        (every? #(or (contains? (second %) :bool) (:nil (second %))) (alts probe)))
      (union-of st [[ex {:bool true}] [[:not ex] {:nil true}]])
      :else (give-up! "some over a collection of unknown size, of a fn that gives other than booleans"))))

(defn- agree!
  "Two aggregates of one kind over one base, of different fns, are equal
  when what they add agrees at a fresh key or index -- enough, since if
  they disagreed anywhere the solver could choose that place.  Noted for
  the new aggregate a against each one before it."
  [st a]
  (doseq [b (:aggs @st)
          ;; the same fn closing over other values is related by congruence
          ;; already; only different fns need agreeing
          :when (and (= (:kind a) (:kind b)) (= (:base a) (:base b))
                     (not= (first (:sig a)) (first (:sig b)))
                     (not (contains? (:agreed @st) [(first (:sig a)) (first (:sig b))])))]
    (let [w (witness-key st (:kt a))
          agree [:= ((:adds a) w) ((:adds b) w)]
          points (distinct (concat (:points a) (:points b)))
          same (if (seq points)
                 (into [:and true] (for [t points] [:= ((:at a) t) ((:at b) t)]))
                 [:= (first ((:at a) nil)) (first ((:at b) nil))])]
      (swap! st #(-> % (update :defs conj [:=> agree same])
                     (update :agreed (fnil conj #{}) [(first (:sig a)) (first (:sig b))])))))
  (swap! st update :aggs (fnil conj []) a))

(defn view-agg
  "The count (kind :count) or the sum (:sum) of view v's elements.

  Over a map of unknown size: the aggregate over the map it was changed
  from, an uninterpreted fn of that map and of what the view's fns close
  over, plus at each key the map stores what the element there adds now
  less what it added before, each key once (a newer store at an equal key
  shadows an older one).  A count is never negative, and at least 1 where
  a key the formula reads is kept.

  Over a vector of unknown length: prefix aggregates of its base, P(0) = 0
  and P(j+1) = P(j) plus what index j adds, the latter at each index the
  formula reads; a slice is P(off+len) - P(off), and the known elements
  after it add their own."
  [st v kind]
  (let [src (:src (:view v))
        ;; a fn of unknown identity -- one closing over a map -- gets an
        ;; aggregate of its own, related to no other
        [id captured] (or (view-sig v) [[:unknown (:n (swap! st update :n inc))] []])]
    (if (:amap src)
      (let [{:keys [base stores]} (:amap src)
            base-view (assoc-in v [:view :src] (assoc-in src [:amap :stores] []))
            args (into (vec (:args base)) captured)
            cB (into [:app (uf! st base [kind id] :fn (count args))] args)
            ks (vec (distinct (map second (reverse stores))))
            add (fn [view k] (let [[c e] (view-at st view k)] (contribution kind c e)))
            deltas (for [i (range (count ks))
                         :let [k (nth ks i)
                               fresh (reduce conj-f true (for [j (range i)] [:not (same-key st k (nth ks j))]))]]
                     [:ite fresh [:- (add v k) (add base-view k)] 0])]
        (when (= :count kind)
          (swap! st #(-> % (update :defs conj [:<= 0 cB])
                         (update :counts (fnil conj []) {:c cB :view base-view}))))
        (agree! st {:kind kind :base base :sig [id captured] :at (fn [x] [cB])
                    :adds (fn [k] (add base-view k)) :kt (:kt (:amap src))})
        (fold (into [:+ cB] deltas)))
      (let [{:keys [base off len sfx]} (:seqv src)
            steps (:steps (:view v))
            args (into (vec (:args base)) captured)
            P (fn [j] (into [:app (uf! st base [:prefix kind id] :fn (inc (count args)))] (conj args j)))
            add (fn [e] (let [[c e] (run-steps st steps true e)] (contribution kind c e)))]
        (swap! st #(-> % (update :defs conj [:= (P 0) 0])
                       (update :prefixes (fnil conj []) {:base base :fact (fn [j] [:= (P [:+ j 1]) [:+ (P j) (add (seq-elem st src j))]])})
                       ;; where the slice starts: its first element's share
                       (update-in [:ground (:id base) (:args base)] (fnil conj []) {:int off})))
        (agree! st {:kind kind :base base :sig [id captured] :at P :points [off [:+ off len]]
                    :adds (fn [i] (add (seq-elem st src (:int i)))) :kt 'Int})
        (fold (into [:+ [:- (P [:+ off len]) (P off)]] (map add sfx)))))))

(defn view-count [st v] (view-agg st v :count))

(defn from-concrete
  "The symbolic value of a plain Clojure value, or nil."
  [st x]
  (cond (sequential? x) (let [vs (map #(from-concrete st %) x)]
                          (when (every? some? vs) {:vec (vec vs) :kind (if (vector? x) :vector :seq)}))
        (set? x) (let [vs (map #(from-concrete st %) x)]
                   (when (every? some? vs) (clj-set (finite-set st (map (fn [v] [true v]) vs) true))))
        (map? x) (let [es (map (fn [[k v]] [(from-concrete st k) (from-concrete st v)]) (sort-by (comp pr-str key) x))]
                   (when (every? #(every? some? %) es)
                     {:map (mapv (fn [[k v]] [true k v]) es)}))
        (fn? x) nil
        :else (try (lit-value st x) (catch clojure.lang.ExceptionInfo _ nil))))

(defn- seqv-get
  "(get x i dflt) of a vector of unknown length: its element at index i; a
  seq has none."
  [st x i dflt]
  (cond
    (not= :vector (:kind (:seqv x))) (if (= :seq (:kind (:seqv x)))
                                       dflt
                                       (unknown-value st 'get [x i]))
    (contains? i :int) (let [[in v] (seq-nth st x (:int i))]
                         (merge-values st in v dflt))
    :else dflt))

(defn- get-value
  "(get x i dflt)."
  [st x i dflt]
  (cond
    (:map x) (map-lookup st x i dflt)
    (:mmap x) (let [[p v] (mlookup st x i)]
                (merge-values st p v dflt))
    (:amap x) (amap-get st x i dflt)
    ;; a vector at an index: its element there; a seq has none
    (:seqv x) (seqv-get st x i dflt)
    ;; get on nil, a number, a keyword or a list is nil
    (or (:nil x) (contains? x :int) (contains? x :const) (contains? x :bool)
        (and (:vec x) (= :seq (:kind x))))
    dflt
    (and (:vec x) (= :vector (:kind x)) (contains? i :int)
         (integer? (fold (:int i))))
    (let [k (fold (:int i)) xs (:vec x)]
      (if (< -1 k (count xs)) (nth xs k) dflt))
    ;; a map, a set, a vector at an unknown index: some value
    :else (unknown-value st 'get [x i])))

(defn core-get [st _ [a b c :as args]]
  (if (<= 2 (count args) 3)
    (let [dflt (if (= 3 (count args)) c {:nil true})]
      ;; what a lookup takes out is no entry it read, unless it is the very
      ;; entry of the map looked in (own-entry)
      (lift2 st (fn [x i] (let [v (unmark (get-value st x i dflt))]
                            (if (:map x) (own-entry x i v) v)))
             a b))
    (give-up! "get with more than a default")))

(defn apply-fn [st fv vs]
  (cond
    (:fn fv) ((:fn fv) vs)
    ;; a map is a fn of its keys
    (and (:map fv) (<= 1 (count vs) 2)) (own-entry fv (first vs) (unmark (map-lookup st fv (first vs) (if (next vs) (second vs) {:nil true}))))
    (and (:amap fv) (<= 1 (count vs) 2)) (unmark (amap-get st fv (first vs) (if (next vs) (second vs) {:nil true})))
    ;; a keyword is a fn of maps: the lookup
    (and (contains? fv :const) (= :keyword (:ctype fv)) (<= 1 (count vs) 2))
    (core-get st 'get (into [(first vs) fv] (rest vs)))
    ;; a set is a fn of its elements: the element when it holds it
    (and (:set fv) (= 1 (count vs)))
    (let [in (define! st :bool ((:mem (:set fv)) (first vs)))]
      (union-of st [[in (first vs)] [[:not in] {:nil true}]]))
    :else (give-up! "applying a value that is not a fn")))

(defn- results
  "The guarded values fn value f's result r stands for: r itself (map),
  or its elements (mapcat)."
  [kind r]
  (if (= 'map kind) [[true r]] (or (:elems (:set r)) (map (fn [x] [true x]) (seq-of r)))))

(defn- finite-image
  "The image of a set of known elements under fn value fv, or the union of
  fv's results."
  [st kind fv sx]
  (let [out (for [[g v] (:elems sx)
                  :let [r (apply-fn st fv [v])]
                  [h w] (results kind r)]
              [(conj-f g h) w])]
    (cond-> (finite-set st out false) (:ordered sx) (assoc-in [:set :ordered] true))))

(defn- translation
  "[g offsets]: result w, there when g holds, as element e moved by a
  fixed offset per part; gives up when it is not."
  [e es [g w]]
  (let [ws (flat w) ecs (flat e)]
    (when-not (and ws (= (count ws) (count ecs)))
      (give-up! "an image that is not the element moved"))
    (let [offs (mapv #(or (offset %1 %2 es) (give-up! "an image that is not a translation"))
                     ws ecs)]
      [g offs])))

(defn image
  "The image of a set of unknown size under fn value f (map), or the
  union of f's results (mapcat).  f is run once on an element of fresh
  variables; each result must be that element plus fixed offsets, so an
  x is in the image when x minus an offset is in the set."
  [st kind fv sx]
  (if (:elems sx)
    (finite-image st kind fv sx)
    (let [e (fresh-like st (or (:elem sx) (give-up! "the image of a set of no known elements")))
          es (set (flat e))
          ndefs (count (:defs @st))
          r (apply-fn st fv [e])
          parts (results kind r)
          _ (when (not= ndefs (count (:defs @st)))
              (give-up! "an image under a fn with tests"))
          inverses (vec (for [part parts] (translation e es part)))]
      {:set {:mem (fn [x]
                    (if-let [xs (flat x)]
                      (into [:or false]
                            (for [[g offs] inverses
                                  :let [pre (mapv (fn [xi o] [:- xi o]) xs offs)
                                        sub (zipmap (flat e) pre)
                                        back (rebuild e pre)]]
                              (conj-f (substitute g sub) ((:mem sx) back))))
                      false))
             :distinct false
             :elem e}})))
