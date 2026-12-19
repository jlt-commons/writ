(ns writ.spec.nondet
  "Nondeterminism as quint simulates it: a counter-based random number
  generator, picking a value out of a set without enumerating it, `nondet
  x = S.oneOf()` with its retries, and `any { A, B, ... }`, the first
  enabled action of a shuffled list.

  Translated from quint (Apache-2.0, Copyright 2022 Informal Systems),
  structure and semantics kept, Rust read as Clojure:

  - evaluator/src/rand.rs and the squares-rnd crate's rand64 it calls
    (Widynski's Squares counter-based RNG, MIT) -> `rand64`, `rng`,
    `next!`.  quint calls `rand64(self.key, self.counter)`, the crate's
    `rand64(counter, key)`, so the crate's KEY is the counter argument
    and the state the key; kept as it is, so a seed gives quint's draws.
  - evaluator/src/picker.rs -> `bounds`, `pick`.
  - evaluator/src/value.rs (cardinality, powerset_at_index,
    is_large_powerset) -> `cardinality`, `powerset-at`, `large-powerset?`.
  - evaluator/src/nondet.rs -> `one-of`, its retry threshold and the
    mixed-radix walk over positions (`increment-positions`).
  - evaluator/src/builtins.rs `actionAny` -> `action-any`.

  quint's sets are values of a sorted set; here a set is a Clojure
  collection (its items in sorted order, as quint's ImmutableSet iterates
  them) or one of the symbolic sets quint keeps unenumerated: `interval`
  (quint's `a.to(b)`), `cross` (tuples), `powerset`, `maps-of`
  (`setOfMaps`), and `Int` and `Nat`."
  (:require [clojure.string :as str]))

;; --- the random numbers (rand.rs, squares-rnd) -----------------------------------------

(def ^:private u32 4294967296)
(def ^:private u64 18446744073709551616)

(def squares-key
  "squares_rnd::KEY, the key quint's Rand is made with."
  0x5d8491e219f6537d)

(defn- word
  "An integer in [0, 2^64) as the signed 64-bit word of the same bits."
  [x]
  (if (< x 9223372036854775808) (long x) (long (-' x u64))))

(defn- swap-halves
  "(x >> 32) | (x << 32) on a 64-bit word."
  [x]
  (bit-or (unsigned-bit-shift-right x 32) (bit-shift-left x 32)))

(defn- sq+
  "x * x + y on 64-bit words, wrapping."
  [x y]
  (unchecked-add (unchecked-multiply x x) y))

(defn- rand64-word
  "rand64 as a signed 64-bit word: the crate's arithmetic is on u64, wrapping, which
  unchecked-multiply and unchecked-add do on longs; no big integers."
  [counter key]
  (let [x (unchecked-multiply (word counter) (word key))
        y x
        z (unchecked-add y (word key))
        x (swap-halves (sq+ x y))
        x (swap-halves (sq+ x z))
        x (swap-halves (sq+ x y))
        t (sq+ x z)
        x (swap-halves t)]
    (bit-xor t (unsigned-bit-shift-right (sq+ x y) 32))))

(defn rand64
  "squares_rnd::rand64(counter, key): Widynski's Squares, five rounds, in [0, 2^64)."
  [counter key]
  (let [r (rand64-word counter key)]
    (if (neg? r) (+' r u64) r)))

(defn rng
  "A generator in state s (Rand::with_state): an atom of its counter."
  ([] (rng (rand-int Integer/MAX_VALUE)))
  ([s] (atom s)))

(defn next!
  "Rand::next: a number in [0, bound), the counter advanced (saturating
  at 2^64 - 1)."
  [r bound]
  (let [c @r
        n (rand64-word squares-key c)]
    (reset! r (min (+' c 1) (dec u64)))
    (cond (not (neg? n)) (mod n bound)
          ;; the word's unsigned value is past 2^63
          (<= bound Long/MAX_VALUE) (Long/remainderUnsigned n (long bound))
          :else (mod (+' n u64) bound))))

(defn next-big!
  "Rand::next_biguint: a number in [0, bound) for a bound past 64 bits.
  quint seeds rand's StdRng from the counter there; StdRng is not here,
  so the number is made of 32-bit draws of `next!`, the counter advanced
  once per draw (new: no StdRng in Clojure)."
  [r bound]
  (if (< bound u64)
    (next! r bound)
    (let [digits (loop [b bound, acc 0, base 1]
                   (if (pos? b)
                     (recur (quot b u32) (+' acc (*' base (next! r u32))) (*' base u32))
                     acc))]
      (mod digits bound))))

;; --- sets ----------------------------------------------------------------------------

(defn interval
  "quint's lo.to(hi): the integers from lo to hi, both in."
  [lo hi]
  {:writ.set/interval [lo hi]})

(defn cross
  "quint's tuples(S1, S2, ...): the tuples, as vectors, of an item of each."
  [& sets]
  {:writ.set/cross (vec sets)})

(defn powerset
  "quint's S.powerset(): the subsets of S."
  [s]
  {:writ.set/powerset s})

(defn maps-of
  "quint's D.setOfMaps(R): the maps from every item of D to an item of R."
  [d r]
  {:writ.set/maps [d r]})

(defn- compare-values
  "quint's order of values, near enough for a set of one kind: numbers,
  strings, keywords by compare; anything else by its printed form."
  [a b]
  (try (compare a b) (catch Throwable _ (compare (pr-str a) (pr-str b)))))

(defn- increasing-numbers?
  "Is s a sequence of numbers, each greater than the one before?"
  [s]
  (and (sequential? s)
       (loop [prev nil, xs (seq s)]
         (if xs
           (let [x (first xs)]
             (and (number? x) (or (nil? prev) (< prev x)) (recur x (next xs))))
           true))))

(defn items
  "The items of a set S in the order quint iterates them: sorted."
  [s]
  (cond
    (map? s)
    (cond (:writ.set/interval s) (let [[lo hi] (:writ.set/interval s)] (range lo (inc hi)))
          (:writ.set/cross s) (reduce (fn [acc xs] (for [a acc, x (items xs)] (conj a x)))
                                      [[]] (:writ.set/cross s))
          (:writ.set/powerset s) (let [base (vec (items (:writ.set/powerset s)))]
                                   (for [i (range (bit-shift-left 1 (count base)))]
                                     (into (sorted-set-by compare-values)
                                           (keep-indexed (fn [j x] (when (bit-test i j) x)) base))))
          (:writ.set/maps s) (let [[d r] (:writ.set/maps s)
                                   ks (items d)]
                               (map #(zipmap ks %) (items (apply cross (repeat (count ks) r)))))
          :else (throw (ex-info (str "not a set: " (pr-str s)) {})))
    (#{'Int 'Nat} s) (throw (ex-info (str "the set " s " is infinite") {}))
    ;; numbers already in increasing order, as a range draws them: sorted and distinct
    (increasing-numbers? s) s
    :else (sort compare-values (distinct s))))

(declare cardinality)

(defn set-form?
  "Is x a set quint's picker takes: a collection, a symbolic set, Int or Nat?"
  [x]
  (or (and (coll? x) (not (map? x)))
      (and (map? x) (some #(contains? x %) [:writ.set/interval :writ.set/cross :writ.set/powerset :writ.set/maps]))
      (contains? #{'Int 'Nat} x)))

(defn large-powerset?
  "Value::is_large_powerset: a powerset whose base has 64 items or more."
  [s]
  (boolean (and (map? s) (:writ.set/powerset s)
                (>= (cardinality (:writ.set/powerset s)) 64))))

(defn cardinality
  "Value::cardinality of a set (finite ones)."
  [s]
  (cond
    (and (map? s) (:writ.set/interval s)) (let [[lo hi] (:writ.set/interval s)] (max 0 (inc (- hi lo))))
    (and (map? s) (:writ.set/cross s)) (reduce *' 1 (map cardinality (:writ.set/cross s)))
    (and (map? s) (:writ.set/powerset s)) (reduce *' 1 (repeat (cardinality (:writ.set/powerset s)) 2))
    (and (map? s) (:writ.set/maps s)) (let [[d r] (:writ.set/maps s)]
                                        (reduce *' 1 (repeat (cardinality d) (cardinality r))))
    (#{'Int 'Nat} s) (throw (ex-info (str "the set " s " is infinite") {}))
    :else (count (distinct s))))

(declare member?)

(defn- symbolic-member?
  "Is v an item of symbolic set s (an interval, cross, powerset or set of maps)?"
  [s v]
  (cond
    (:writ.set/interval s)
    (let [[lo hi] (:writ.set/interval s)] (and (integer? v) (<= lo v hi)))
    (:writ.set/cross s)
    (let [ss (:writ.set/cross s)]
      (and (sequential? v) (= (count ss) (count v)) (every? true? (map member? ss v))))
    (:writ.set/powerset s)
    (and (set? v) (every? #(member? (:writ.set/powerset s) %) v))
    (:writ.set/maps s)
    (let [[d r] (:writ.set/maps s)]
      (and (map? v) (= (count v) (cardinality d)) (every? #(member? d %) (keys v))
           (every? #(member? r %) (vals v))))
    :else (throw (ex-info (str "not a set: " (pr-str s)) {}))))

(defn member?
  "Is v an item of set S?  Read off a symbolic set's form, never by walking its items,
  which for an interval to MAX_UINT, or the maps into one, would never end."
  [s v]
  (cond
    (= 'Int s) (integer? v)
    (= 'Nat s) (and (integer? v) (not (neg? v)))
    (map? s) (symbolic-member? s v)
    (set? s) (contains? s v)
    :else (boolean (some #(= v %) s))))

;; --- values a witness search tries beside quint's picks -------------------------------------

(def ^:private max-harvest
  "The most parts of a state candidates looks through."
  2048)

(defn- parts
  "The values in x, x first, then its items, keys and values, breadth first, at most
  max-harvest of them."
  [x]
  (loop [q (conj clojure.lang.PersistentQueue/EMPTY x), out []]
    (if (or (empty? q) (>= (count out) max-harvest))
      out
      (let [v (peek q)
            kids (cond (map? v) (concat (keys v) (vals v))
                       (coll? v) (seq v))]
        (recur (into (pop q) kids) (conj out v))))))

(defn- numeric? [s]
  (or (contains? #{'Int 'Nat} s) (and (map? s) (:writ.set/interval s))))

(defn candidates
  "The values a search for a witness tries from set s at state x, beside the ones quint's
  picker draws: from a set of numbers, its bounds, 0, 1 and -1, and every integer of x
  with the ones either side of it; from any set, every value inside x.  Only members of s,
  each once: a value tried is one s holds, so a run that takes it is a run of the spec."
  [s x]
  (let [ps (parts x)
        ints (when (numeric? s)
               (concat (when-let [[lo hi] (:writ.set/interval s)] [lo (+' lo 1) (-' hi 1) hi])
                       [0 1 -1]
                       (mapcat (fn [n] [n (-' n 1) (+' n 1)]) (filter integer? ps))))]
    (into [] (comp (distinct) (filter #(try (member? s %) (catch Throwable _ false))))
          (concat ints ps))))

;; --- the picker (picker.rs) --------------------------------------------------------------

(defn bounds
  "Value::bounds: the ranges of the numbers `pick` takes to pick an item
  of S, one per number."
  [s]
  (cond
    (and (map? s) (:writ.set/cross s)) (mapv cardinality (:writ.set/cross s))
    (and (map? s) (:writ.set/powerset s))
    (if (large-powerset? s)
      ;; the u32 digits of 2^n, least significant first, as quint gives them
      (loop [c (reduce *' 1 (repeat (cardinality (:writ.set/powerset s)) 2)), ds []]
        (if (pos? c) (recur (quot c u32) (conj ds (mod c u32))) ds))
      [(cardinality s)])
    (and (map? s) (:writ.set/maps s))
    (let [[d r] (:writ.set/maps s)]
      (vec (apply concat (repeat (cardinality d) (bounds r)))))
    (= 'Int s) [(dec u64)]
    (= 'Nat s) [(inc Long/MAX_VALUE)]
    :else [(cardinality s)]))

(defn powerset-at
  "powerset_at_index: the subset of base whose j-th item is in where bit
  j of i is set."
  [base i]
  (into (sorted-set-by compare-values)
        (keep-indexed (fn [j x] (when (odd? (quot i (reduce *' 1 (repeat j 2)))) x)) (vec (items base)))))

(defn pick
  "Value::pick: the item of S the numbers of idx (a seq, consumed as
  quint's iterator is) stand for, without enumerating S.  [item rest-idx]."
  [s idx]
  (letfn [(one [idx] (if (seq idx) [(first idx) (rest idx)]
                         (throw (ex-info "Internal error: too few positions" {}))))]
    (cond
      (and (map? s) (:writ.set/interval s))
      (let [[i idx] (one idx) [lo hi] (:writ.set/interval s)]
        (assert (<= i (- hi lo)))
        [(+ lo i) idx])
      (and (map? s) (:writ.set/cross s))
      (reduce (fn [[acc idx] x] (let [[v idx] (pick x idx)] [(conj acc v) idx]))
              [[] idx] (:writ.set/cross s))
      (and (map? s) (:writ.set/powerset s))
      (if (large-powerset? s)
        ;; the u32 digits reassembled into one number
        (let [big (reduce +' 0 (map-indexed (fn [k d] (*' d (reduce *' 1 (repeat k u32)))) idx))]
          [(powerset-at (:writ.set/powerset s) big) nil])
        (let [[i idx] (one idx)] [(powerset-at (:writ.set/powerset s) i) idx]))
      (and (map? s) (:writ.set/maps s))
      (let [[d r] (:writ.set/maps s)]
        (if (zero? (cardinality d))
          ;; as TLC: an empty domain gives the set of the one empty map
          [{} idx]
          (do (when-not (#{'Int 'Nat} r) (assert (pos? (cardinality r)) "Range can't be zero"))
              (reduce (fn [[m idx] k] (let [[v idx] (pick r idx)] [(assoc m k v) idx]))
                      [{} idx] (items d)))))
      ;; an Int from the whole of i64: the index offset by i64::MIN
      (= 'Int s) (let [[i idx] (one idx)] [(+' i Long/MIN_VALUE) idx])
      (= 'Nat s) (let [[i idx] (one idx)] [i idx])
      :else (let [[i idx] (one idx)] [(nth (vec (items s)) i) idx]))))

(defn pick-value
  "The item of S at positions (picker.rs's pick, its rest dropped)."
  [s positions]
  (first (pick s (seq positions))))

;; --- oneOf with retries (nondet.rs) ------------------------------------------------------

(def retry-threshold
  "QUINT_RETRY_NONDET_SMALLER_THAN's default: a set whose every bound is
  below it is retried, position by position, until the body holds."
  100)

(defn- retry?
  "should_retry_nondet: every bound below the threshold (finite ones only)."
  [bs]
  (every? #(< % retry-threshold) bs))

(defn increment-positions
  "increment_positions: positions counted on by one in the mixed radix of
  bounds, wrapping round to all zeros."
  [positions bs]
  (loop [i (dec (count positions)), ps positions]
    (cond (neg? i) ps
          (< (nth ps i) (dec (nth bs i))) (assoc ps i (inc (nth ps i)))
          :else (recur (dec i) (assoc ps i 0)))))

(defn- mark! [exhausted? v] (when exhausted? (reset! exhausted? v)))

(defn- retried
  "The loop of eval_nondet_one_of over a set s of bounds bs: (body x) at
  positions from original on, while it gives false and again?, until
  every position was tried."
  [r s bs body exhausted? xs]
  (let [original (mapv #(next! r %) bs)
        again? (retry? bs)
        ;; a plain collection's items, sorted once (pick's own way), not at every position
        at (if xs #(nth xs (first %)) #(pick-value s %))]
    (loop [ps original]
      (let [result (body (at ps))
            ps' (when (and (false? result) again?) (increment-positions ps bs))]
        (cond (nil? ps') (do (when (false? result) (mark! exhausted? false)) result)
              (= ps' original) (do (mark! exhausted? true) result)
              :else (recur ps'))))))

(defn one-of
  "eval_nondet_one_of: `nondet x = S.oneOf() body`.  Picks x from S at
  random positions and runs (body x); while it gives false and S is
  small, the next positions, until it does not or every position was
  tried.  The empty set gives false: an action that draws from it is not
  enabled.  A large powerset is picked once.  Returns what body gives,
  false (not nil) when it is never enabled; `exhausted?` (an atom, when
  given) is set when a false result tried every value of S, so a caller
  knows not enabled from not found."
  ([r s body] (one-of r s body nil))
  ([r s body exhausted?]
   (if (large-powerset? s)
     (let [n (cardinality (:writ.set/powerset s))
           i (next-big! r (reduce *' 1 (repeat n 2)))]
       (body (powerset-at (:writ.set/powerset s) i)))
     (let [;; a collection, not a symbolic set: its items once, and its bound their count
           xs (when-not (or (map? s) (symbol? s)) (vec (items s)))
           bs (if xs [(count xs)] (bounds s))]
       (if (some zero? bs)
         (do (mark! exhausted? true) false)
         (retried r s bs body exhausted? xs))))))

;; --- any (builtins.rs actionAny) -----------------------------------------------------------

(defn shuffled
  "The indices 0..n-1 shuffled as actionAny does (Fisher-Yates, from the
  last index down)."
  [r n]
  (loop [i (dec n), v (vec (range n))]
    (if (neg? i)
      v
      (let [j (next! r (inc i))]
        (recur (dec i) (assoc v i (nth v j) j (nth v i)))))))

(defn action-any
  "actionAny: the actions (fns of no argument, each false when it is not
  enabled, else what it did) tried in a shuffled order until one is
  enabled; its result, or false when none is.  quint restores the next
  state before each try; these actions change nothing until enabled, so
  nothing is restored."
  [r actions]
  (let [as (vec actions)]
    (loop [is (shuffled r (count as))]
      (if-let [i (first is)]
        (let [x ((nth as i))]
          (if (false? x) (recur (rest is)) x))
        false))))

(defn shown
  "A set as a spec writes it."
  [s]
  (cond (and (map? s) (:writ.set/interval s)) (str "(interval " (str/join " " (:writ.set/interval s)) ")")
        (and (map? s) (:writ.set/cross s)) (str "(cross " (str/join " " (map shown (:writ.set/cross s))) ")")
        (and (map? s) (:writ.set/powerset s)) (str "(powerset " (shown (:writ.set/powerset s)) ")")
        (and (map? s) (:writ.set/maps s)) (str "(maps-of " (str/join " " (map shown (:writ.set/maps s))) ")")
        :else (pr-str s)))
