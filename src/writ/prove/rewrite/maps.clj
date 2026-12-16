(ns writ.prove.rewrite.maps
  "Rewrite rules for maps: lookups, membership, assoc and dissoc on literal
  keys, and reads through merges, folds and filters of maps."
  (:require [writ.prove.rewrite.known :refer [exact-scalar? record-type? term-type]]
            [writ.prove.term :as t :refer [head]]))

;; --- maps on literal keys ------------------------------------------------------
;; A lookup through an assoc or a dissoc on a literal key is decided by the
;; key: the same key is the value set (or gone), another key looks further
;; in.  Only keys = compares exactly, so no NaN key and no float; on a
;; value that is not a map these throw, and a rule holds where its left
;; side returns.

(defn exact-key? [k] (and (= :lit (head k)) (exact-scalar? (second k))))

(def ^:private array-map-limit
  "The most keys a map keeps in the order they went in, on Jolt: a map
  literal, or assoc onto one, is an array map up to this many, a hash map
  past it."
  64)

(defn- map-build
  "[head [[k v] ...]] of a map term on exact literal keys: its head,
  array-map or hash-map, and its entries in the order it holds them, a
  key given twice where it went first, with its last value, as assoc puts
  it.  nil for any other term.  On Jolt a map literal and what assoc
  builds on one keep their keys in the order they went in, and hash-map's
  are in hash order: two maps of one set of keys are = but their keys may
  come in another order, so a rule keeps the order and the head a map is
  built with, and a term is one value."
  [x]
  (when (and (= :call (head x)) (contains? '#{hash-map array-map} (second x)) (even? (count (drop 2 x))))
    (let [kvs (partition 2 (drop 2 x))]
      (when (every? (comp exact-key? first) kvs)
        ;; hash-map of nothing is an array map on Jolt
        [(if (empty? kvs) 'array-map (second x))
         (reduce (fn [es [k v]]
                   (if-let [i (first (keep-indexed (fn [i [k2]] (when (= k k2) i)) es))]
                     (assoc es i [k v])
                     (conj es [k v])))
                 [] kvs)]))))

(defn- map-entries
  "The entries of a map term on exact literal keys, as [[k v] ...], or nil."
  [x]
  (second (map-build x)))

(defn- build->term
  "The map term of head h and entries es: an array map past its limit is
  a hash map, and hash-map of nothing is an array map, as on Jolt."
  [h es]
  (let [h (cond (and (= 'array-map h) (< array-map-limit (count es))) 'hash-map
                (empty? es) 'array-map
                :else h)]
    (into [:call h] (mapcat identity es))))

(defn- map-lookup
  "(get m k d) on an exact key k, when m's make-up decides it: `found` of
  the value when k is there, `absent` when it is not, or a rewrite into m's
  own lookup.  nil when it does not."
  [m k found absent further]
  (cond
    (= t/tnil m) absent
    (and (= :call (head m)) (= 'assoc (second m)) (= 5 (count m)) (exact-key? (nth m 3)))
    (if (= k (nth m 3)) (found (nth m 4)) (further (nth m 2)))
    (and (= :call (head m)) (= 'dissoc (second m)) (= 4 (count m)) (exact-key? (nth m 3)))
    (if (= k (nth m 3)) absent (further (nth m 2)))
    :else
    (when-let [es (map-entries m)]
      (if-let [[_ v] (first (filter #(= k (first %)) es))] (found v) absent))))

(defn- non-nil-map?
  "Is term m a map, never nil: built by hash-map or assoc, a dissoc of
  one, or of a record or Map type?"
  [ctx m]
  (or (and (= :call (head m)) (contains? '#{hash-map array-map assoc} (second m)))
      (and (= :call (head m)) (= 'dissoc (second m)) (non-nil-map? ctx (nth m 2)))
      (let [ty (term-type ctx m)]
        (or (record-type? ty) (and (seq? ty) (= 'Map (first ty)))))))

(defn- entry-key?
  "Is t a read of the key of map entry e?"
  [e t]
  (or (= t [:call 'key e]) (= t [:call 'first e])
      (= t [:call 'nth e [:lit 0]]) (= t [:call 'nth e [:lit 0] t/tnil])))

(defn- entry-val?
  "Is t a read of the value of map entry e?"
  [e t]
  (or (= t [:call 'val e]) (= t [:call 'second e]) (= t [:call 'first [:call 'rest e]])
      (= t [:call 'nth e [:lit 1]]) (= t [:call 'nth e [:lit 1] t/tnil])))

(defn- step-at-key
  "Step value v with acc read at the entry's key as init at k, and the
  entry read as k and coll's value there.  Top down: the read of acc at
  the entry's key goes whole."
  [v acc e init coll k]
  ((fn rd [x]
     (cond
       (and (= :call (head x)) (= 'get (second x)) (<= 4 (count x) 5)
            (= acc (nth x 2)) (entry-key? e (nth x 3)))
       (into [:call 'get init k] (map rd (drop 4 x)))
       (entry-key? e x) k
       (entry-val? e x) [:call 'get coll k]
       (and (vector? x) (not= :lit (head x))) (into [(first x)] (map rd) (rest x))
       :else x))
   v))

(defn- keyed-fold-get
  "(get (reduce f init m) k d?), where m is a map and f a fn literal whose
  step is (assoc acc K V), K the entry's key and V reading acc only at K:
  each key of m is visited once, and no step touches another key, so the
  fold at k is its one step there, (contains? m k), or else init at k.
  nil when the fold is not of that shape."
  [ctx m-red k dflt]
  (let [[_ _ f init coll] (when (and (= :call (head m-red)) (= 'reduce (second m-red)) (= 5 (count m-red)))
                            m-red)
        [_ ps body] (when (= :fn (head f)) f)
        [acc e] ps
        a-map? (or (= t/tnil coll) (non-nil-map? ctx coll))]
    (when (and (= 2 (count ps)) a-map? (= :call (head body)) (= 'assoc (second body)) (= 5 (count body))
               (= acc (nth body 2)) (entry-key? e (nth body 3)))
      (let [v* (step-at-key (nth body 4) acc e init coll k)]
        (when-not (some #{acc e} (t/vars v*))
          [:if [:call 'contains? coll k] v* (into [:call 'get init k] dflt)])))))

(defn- a-map?
  "Is term m a map or nil, by its form or its type?"
  [ctx m]
  (or (= t/tnil m) (non-nil-map? ctx m)
      (and (= :call (head m)) (contains? '#{merge merge-with zipmap} (second m)))))

(defn- filtered-map
  "[f src] when m is (into {} (filter f src)), src a map or nil: src's
  entries that pass f.  nil otherwise."
  [ctx m]
  (when (and (= :call (head m)) (= 'into (second m)) (= 4 (count m))
             (contains? #{[:call 'hash-map] [:call 'array-map]} (nth m 2)) (= :call (head (nth m 3))) (= 'filter (second (nth m 3)))
             (= 4 (count (nth m 3))) (a-map? ctx (nth (nth m 3) 3)))
    (let [[_ _ f src] (nth m 3)] [f src])))

(defn- zipmap-keys
  "[c r] when m is (zipmap (keys c) r), c a map or nil, and r a call of
  repeat.  nil otherwise."
  [ctx m]
  (when (and (= :call (head m)) (= 'zipmap (second m)) (= 4 (count m))
             (= :call (head (nth m 2))) (= 'keys (second (nth m 2))) (a-map? ctx (nth (nth m 2) 2))
             (= :call (head (nth m 3))) (= 'repeat (second (nth m 3))))
    [(nth (nth m 2) 2) (nth m 3)]))

(defn- merged-get
  "(get m k d?) where m is (merge a b), (merge-with f a b) or (zipmap (keys
  c) (repeat x)), each a map or nil: read through to the parts, each at k.
  nil for any other m."
  [ctx m k dflt]
  (let [[_ g & ms] (when (= :call (head m)) m)
        at (fn [x] (into [:call 'get x k] dflt))
        has (fn [x] [:call 'contains? x k])
        d (if (seq dflt) (first dflt) t/tnil)]
    (cond
      (and (= 'merge g) (= 2 (count ms)) (every? #(a-map? ctx %) ms))
      (let [[a b] ms] [:if (has b) [:call 'get b k] (at a)])
      (and (= 'merge-with g) (= 3 (count ms)) (every? #(a-map? ctx %) (rest ms)))
      (let [[f a b] ms]
        [:if (has b) [:if (has a) [:ap f [:call 'get a k] [:call 'get b k]] [:call 'get b k]] (at a)])
      ;; (into {} (filter f m)): m's entries that pass f
      (filtered-map ctx m)
      (let [[f src] (filtered-map ctx m)]
        [:if (has src) [:if [:ap f [:call 'vector k [:call 'get src k]]] [:call 'get src k] d] d])
      ;; every key of c, each holding x
      (= 3 (count (second (zipmap-keys ctx m))))
      (let [[c r] (zipmap-keys ctx m)]
        [:if (has c) (nth r 2) d])
      :else nil)))

(defn- get-rule*
  "get's rules after those that read m's make-up: a key an assoc just set,
  and a key the facts say m holds or not, or a literal map read at a key
  not known yet."
  [ctx m k args]
  (let [n (count args)]
    (cond
      ;; the key an assoc just set, whatever it is: its value
      (and (<= 2 n 3) (= :call (head m)) (= 'assoc (second m)) (= 5 (count m)) (= k (nth m 3)))
      (nth m 4)
      ;; a key the facts say the map holds: the default is not read
      (and (= 3 n) (true? (get (:facts ctx) [:call 'contains? m k])))
      [:call 'get m k]
      ;; a key the facts say the map does not hold: the default
      (and (<= 2 n 3) (false? (get (:facts ctx) [:call 'contains? m k])))
      (if (= 3 n) (nth args 2) t/tnil)
      ;; a literal map read at a key not known yet: its entries one
      ;; after another, so a case on the key decides it
      (and (<= 2 n 3) (not (exact-key? k)))
      (when-let [es (map-entries m)]
        (when (<= (count es) 8)
          (reduce (fn [else [ek v]] [:if [:call '= k ek] v else])
                  (if (= 3 n) (nth args 2) t/tnil)
                  (reverse es))))
      :else nil)))

(defn- get-rule
  "(get m k d?): through m's make-up on an exact key, a fold that sets
  each key of a map once, or maps merged -- the later map's where it holds
  the key -- and then get-rule*."
  [ctx m k args]
  (let [n (count args)]
    (if (and (<= 2 n 3) (exact-key? k))
      (map-lookup m k identity (if (= 3 n) (nth args 2) t/tnil)
                  #(into [:call 'get % k] (drop 2 args)))
      (or (when (<= 2 n 3)
            (or (keyed-fold-get ctx m k (drop 2 args))
                (merged-get ctx m k (drop 2 args))))
          (get-rule* ctx m k args)))))

(defn- contains-rule
  "(contains? m k): through m's make-up on an exact key; a key of maps
  merged is a key of either."
  [ctx m k n]
  (cond
    (and (= 2 n) (exact-key? k))
    (map-lookup m k (constantly [:lit true]) [:lit false] #(vector :call 'contains? % k))
    (and (= 2 n) (= :call (head m)) (contains? '#{merge merge-with} (second m))
         (every? #(a-map? ctx %) (take-last 2 (drop 2 m))))
    (let [[a b] (take-last 2 (drop 2 m))]
      [:if [:call 'contains? a k] [:lit true] [:call 'contains? b k]])
    (and (= 2 n) (filtered-map ctx m))
    (let [[f src] (filtered-map ctx m)]
      [:if [:call 'contains? src k] [:call 'boolean [:ap f [:call 'vector k [:call 'get src k]]]] [:lit false]])
    (and (= 2 n) (zipmap-keys ctx m))
    [:call 'contains? (first (zipmap-keys ctx m)) k]
    :else nil))

(defn- assoc-rule
  "An assoc of several keys is one after another; a second assoc of a key
  replaces the first."
  [m k args]
  (let [n (count args)]
    (cond
      (and (< 3 n) (odd? n))
      (reduce (fn [acc [k v]] [:call 'assoc acc k v]) m (partition 2 (rest args)))
      (and (= 3 n) (exact-key? k))
      (cond
        (and (= :call (head m)) (= 'assoc (second m)) (= 5 (count m)) (= k (nth m 3)))
        [:call 'assoc (nth m 2) k (nth args 2)]
        ;; in place, or after the others: the order the map holds them
        (map-build m)
        (let [[h es] (map-build m)]
          (build->term h (if-let [i (first (keep-indexed (fn [i [k2]] (when (= k k2) i)) es))]
                           (assoc es i [k (nth args 2)])
                           (conj es [k (nth args 2)]))))
        :else nil)
      :else nil)))

(defn- dissoc-of-assoc
  "(dissoc (assoc m' k' v) k) on exact keys."
  [ctx m k]
  (cond
    ;; on nil, the assoc makes a map and the dissoc leaves it
    ;; empty, where a dissoc of nil is nil
    (not= k (nth m 3)) [:call 'assoc [:call 'dissoc (nth m 2) k] (nth m 3) (nth m 4)]
    (non-nil-map? ctx (nth m 2)) [:call 'dissoc (nth m 2) k]
    :else nil))

(defn- dissoc-rule
  "A dissoc of several keys is one after another; of one exact key, it
  is decided by m's make-up."
  [ctx m k args]
  (let [n (count args)]
    (cond
      (< 2 n) (reduce (fn [acc k] [:call 'dissoc acc k]) m (rest args))
      (and (= 2 n) (exact-key? k))
      (cond
        (= t/tnil m) t/tnil
        (and (= :call (head m)) (= 'assoc (second m)) (= 5 (count m)) (exact-key? (nth m 3)))
        (dissoc-of-assoc ctx m k)
        (and (= :call (head m)) (= 'dissoc (second m)) (= 4 (count m)) (= k (nth m 3)))
        m
        ;; a hash map left empty stays one, which hash-map of nothing is not
        (and (map-build m) (not (and (= 'hash-map (first (map-build m))) (every? #(= k (first %)) (second (map-build m))))))
        (let [[h es] (map-build m)] (build->term h (vec (remove #(= k (first %)) es))))
        :else nil)
      :else nil)))

(defn- closed-rule
  "(closed? m ks), ks a set of exact literals: decided by m's make-up.  nil
  is no map; a literal map's keys are known; an assoc of a key of ks is
  closed when what it is assoc'd onto is (or is nil, which it makes a map
  of that key alone), of another key never; a dissoc of a key of ks is
  closed when what it is dissoc'd from is."
  [m ks n]
  (let [vs (when (and (= 2 n) (= :call (head ks)) (= 'hash-set (second ks)) (every? exact-key? (drop 2 ks)))
             (set (map second (drop 2 ks))))
        self 'writ.prove.term/closed?]
    (when vs
      (cond
        (= t/tnil m) [:lit false]
        (and (= :call (head m)) (= 'assoc (second m)) (= 5 (count m)) (exact-key? (nth m 3)))
        (if (contains? vs (second (nth m 3)))
          [:if [:call 'nil? (nth m 2)] [:lit true] [:call self (nth m 2) ks]]
          [:lit false])
        (and (= :call (head m)) (= 'dissoc (second m)) (= 4 (count m)) (exact-key? (nth m 3))
             (contains? vs (second (nth m 3))))
        [:call self (nth m 2) ks]
        (map-entries m) [:lit (every? #(contains? vs (second (first %))) (map-entries m))]
        :else nil))))

(defn- map-equal-rule
  "(= a b) or (same a b) of two map terms on exact literal keys: maps are
  equal by their entries, in whatever order they hold them, so of other
  keys they differ, and of the same keys they are equal when each key's
  values are."
  [f [a b :as args]]
  (when (= 2 (count args))
    (let [ea (map-entries a) eb (map-entries b)]
      (when (and ea eb)
        (let [mb (into {} eb)]
          (if (not= (set (map first ea)) (set (keys mb)))
            [:lit false]
            (reduce (fn [acc [k v]] [:if [:call f v (get mb k)] acc [:lit false]])
                    [:lit true] (reverse ea))))))))

(defn map-rule
  "get, contains?, assoc and dissoc on literal keys; an assoc or dissoc of
  several keys is one after another."
  [ctx f args]
  (let [n (count args) [m k] args]
    (case f
      get (get-rule ctx m k args)
      contains? (contains-rule ctx m k n)
      assoc (assoc-rule m k args)
      ;; a map is not a seq, and nor is nil
      seq? (when (and (= 1 n) (or (= t/tnil m) (non-nil-map? ctx m))) [:lit false])
      dissoc (dissoc-rule ctx m k args)
      writ.prove.term/closed? (closed-rule m k n)
      (= writ.prove.term/same) (map-equal-rule f args)
      nil)))
