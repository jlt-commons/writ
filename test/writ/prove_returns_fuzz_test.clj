(ns writ.prove-returns-fuzz-test
  "The return check against clojure.core: no theorem says what it claims of
  a core fn, so random terms do.  Where it says a term returns, the term is
  run, with all its value holds, at values of its variables' types; where it
  gives a type, the value is held to it.  The seeds are fixed, so a run
  draws the terms the last one did."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.prove :as prover]
            [writ.prove.returns.asking :as asking]
            [writ.prove.returns.check :as returns]
            [writ.prove.returns.core :as core]
            [writ.prove.returns.infer :as infer]
            [writ.prove.returns.types :as ty]
            [writ.prove.rewrite :as rw]
            [writ.prove.scheme :as sc]
            [writ.prove.term :as t]
            [writ.prove.translate :as tr]))

;; --- what terms are made of --------------------------------------------------------

(def ^:private fns
  '[(ns writ.prove-returns-fuzz-test.fns)
    (defn len [xs] (if (empty? xs) 0 (inc (len (rest xs)))))
    (defn last-of [xs] (if (empty? (rest xs)) (first xs) (last-of (rest xs))))
    (defn find-i [v i] (if (< i (count v)) (if (= 0 (nth v i)) i (find-i v (inc i))) nil))
    (defn sum [v] (if (empty? v) 0 (+ (first v) (sum (rest v)))))
    (defn down [n] (if (zero? n) 0 (down (dec n))))
    (defn tagged [x] (case x 0 [:none] 1 [:some x]))
    (defn need-vec [v] (if (vector? v) 1 (nth [] 5)))
    (defn ident [x] x)
    (defn mapped [xs] (map inc xs))
    (defn firsts [xs] (map first xs))
    (defn kept [xs] (filter pos? xs))
    (defn snd [x y] y)
    (defn look [m k] (if (contains? m k) (inc (get m k)) 0))])

(def ^:private host
  "The same fns, to run."
  (binding [*ns* (create-ns 'writ.prove-returns-fuzz-test.fns)]
    (refer 'clojure.core)
    (doseq [form (rest fns)] (eval form))
    *ns*))

(def ^:private fn-arities
  (into {} (for [[_ nm params] (rest fns)] [(symbol (str (ns-name host)) (name nm)) (count params)])))

(def ^:private fuzzed
  "The names of fns, as a form calls them."
  (into {} (for [q (keys fn-arities)] [(symbol (name q)) q])))

(defn- named
  "form with each of fns by its full name."
  [form]
  (walk/postwalk #(get fuzzed % %) form))

(def ^:private tenv
  '{Shape {:arity 0 :params [] :ctors {dot {:fields []} circle {:fields [Nat]} box {:fields [Int Keyword]}}}})

(def ^:private samples
  "Values of each type a variable may have."
  (merge
    '{Nat [0 1 7] Int [-3 0 2] Bool [true false] Keyword [:a :dot] String ["" "ab"] Symbol [a b]
      Any [nil :k -1 0 1 "s" [] [1 :a] {} {:a nil} () 1.5 false [:circle] #{1}]
      (Vec Nat) [[] [0] [3 1 0]] (Vec Int) [[] [-3 0] [5 -1 2]] (Vec Keyword) [[] [:b :a]]
      (Vec Any) [[] [nil] [:a 3 nil "x" [1]]]
      (List Nat) [() (2) (0 5 1)] (List Any) [() (nil) (:a 1)]
      (Set Nat) [#{} #{0} #{1 2}] (Set Keyword) [#{} #{:a :b}]
      (Vec (Vec Nat)) [[] [[]] [[1 0] [2]]] (Maybe Nat) [nil 0 3] (Maybe (Vec Nat)) [nil [] [4 0]]
      (Map Keyword Nat) [{} {:a 1} {:a 0 :b 2}] (Map Any Any) [{} {nil nil} {:a "x" 1 [2]}]
      (Map Keyword (Maybe Int)) [{} {:a nil :b -1}]
      (Map Keyword (Map Keyword Nat)) [{} {:a {}} {:a {:b 1}}]
      {:a Nat :b (Vec Nat)} [{:a 0 :b []} {:a 2 :b [1 0]}] {:a (Maybe Nat)} [{:a nil} {:a 3}]
      {:a {:b Nat} :c Nat} [{:a {:b 0} :c 1} {:a {:b 2} :c 3}]
      (Tuple Nat Keyword) [[0 :a] [4 :b]] (Vec (Tuple Int Int)) [[] [[1 -2] [0 0]]]
      Shape [[:dot] [:circle 0] [:box -1 :a]] (Vec Shape) [[] [[:dot]] [[:circle 3] [:box 0 :b]]]}
    {(list ::ty/Seq 'Nat) [[] [0] '() '(3 1) (range 4)]
     (list ::ty/Seq 'Int) [[] [-3 0] '(5 -1 2) (range -2 3)]
     (list ::ty/Seq 'Any) [[] [nil] '(1 :a) (range 3)]}))

(def ^:private sorted-samples
  "Samples extending the pool with concrete sorted-set and sorted-map values
  for Set, Map, record, and Any types."
  (merge-with into samples
              {'Any [(sorted-map 1 2) (sorted-map 24 1) (sorted-set 1)]
               '(Set Nat) [(sorted-set) (sorted-set 0 1)]
               '(Set Keyword) [(sorted-set :a :b)]
               '(Map Keyword Nat) [(sorted-map :a 1) (sorted-map :a 0 :b 2)]
               '(Map Any Any) [(sorted-map 1 2) (sorted-map 24 1) (sorted-map :a 1)
                               (sorted-map-by (fn [a b]
                                                (if (= (vector? a) (vector? b))
                                                  (compare (pr-str a) (pr-str b))
                                                  (if (vector? a) -1 1)))
                                              [1] 10 (list 1) 20)]
               '(Map Keyword (Maybe Int)) [(sorted-map :a nil :b -1)]
               '(Map Keyword (Map Keyword Nat)) [(sorted-map :a (sorted-map :b 1)) {:a (sorted-map :b 1)}]
               '{:a Nat :b (Vec Nat)} [(sorted-map :a 0 :b [])]
               '{:a (Maybe Nat)} [(sorted-map :a 3)]
               '{:a {:b Nat} :c Nat} [(sorted-map :a (sorted-map :b 0) :c 1) {:a (sorted-map :b 0) :c 1}]}))

(def ^:private core-arities
  '{str [1 2] list [0 1 2] vector [0 1 2] hash-set [0 1 2] writ.prove.term/same [2] = [2] not= [2]
    not [1] nil? [1] some? [1] true? [1] false? [1] boolean [1] boolean? [1] keyword? [1] symbol? [1]
    string? [1] char? [1] number? [1] integer? [1] map? [1] vector? [1] sequential? [1] set? [1] fn? [1]
    identity [1] pos? [1] neg? [1] zero? [1] even? [1] odd? [1] abs [1] inc [1] dec [1] + [1 2 3] * [2]
    - [1 2] < [2] <= [2 3] > [2] >= [2] min [1 2] max [1 2] quot [2] rem [2] mod [2]
    bit-shift-left [2] bit-shift-right [2] seq [1] first [1]
    second [1] rest [1] next [1] empty? [1] count [1] last [1] butlast [1] reverse [1] distinct [1] vec [1]
    keys [1] vals [1] key [1] val [1] keyword [1 2] name [1] hash-map [0 2] array-map [2 4] take [2] drop [2]
    nth [2 3] subvec [2 3] get [2 3] get-in [2 3] contains? [2] assoc [3] assoc-in [3]
    dissoc [1 2] disj [1 2 3] merge [0 1 2] set [1] cons [2] concat [0 1 2] conj [2 3] into [0 1 2]
    zipmap [2] range [1 2] repeat [2] sort [1]})

(def ^:private over-each '[map mapv filter filterv remove keep every? some mapcat not-any?])

(def ^:private element-fns
  '[inc dec first second rest count pos? zero? keyword? nil? identity vec seq not str empty? abs even? vector
    last butlast keys key val name keyword :a
    (comp inc inc) (comp str inc) (complement pos?) (complement nil?)
    (fn [e] (nth e 0)) (fn [e] (get e :a)) (fn [e] (+ e 1)) (fn [e] (quot 6 e)) (fn [e] [e e])
    (fn [e] (if (pos? e) e nil)) (fn [e] (if (nil? e) 0 (inc e))) (fn [e] (case e :a 1 :b 2))
    (fn [e] (nth y e)) (hash-set x) (hash-set 0 1 nil) len tagged ident sum down])

(def ^:private folding-fns
  '[+ * max min conj - (fn [a e] (+ a e)) (fn [a e] (conj a e)) (fn [a e] e) (fn [a e] (if (pos? e) a nil))
    (fn [a e] (assoc a e 1)) (fn [a e] (concat a e)) (fn [a e] (inc a))])

(def ^:private literals '[0 1 -2 :a :b "s" nil true [] [1] {} {:a 1} (list) [:circle 2]])

(def ^:private shaped
  "Forms whose arguments are mostly ones they take, by the kind of value
  they give: a term of any kind almost never is a divisor or an index that
  the check can see is one."
  '{Int [(quot Int Divisor) (rem Int Divisor) (mod Int Divisor) (+ Int Int) (- Int Int) (* Int Int) (count Seq)
         (abs Int) (inc Int) (dec Int) (min Int Int) (max Int Int) (if (= 0 Int) 1 Int) (reduce + 0 Ints) (apply + Ints) (down Nat)
         (bit-shift-left 1 (min Nat 10)) (bit-shift-right (min (count Seq) 64) 1)
         (let [d Int] (if (= 0 d) 0 (quot 12 d))) (let [d Int] (if (zero? d) 0 (rem 12 d)))
         (let [d Int] (if (pos? d) (mod Int d) 0)) (let [f (comp inc dec)] (f Int))
         (let [n Int] (if (and (<= 0 n) (< n 8)) (bit-shift-left n 2) 0))
         (let [n Int] (if (and (<= 0 n) (< n 8)) (bit-shift-right n 1) 0))
         (let [_ Seq] Int) (do Int Int)]
    Nat [(count Seq) (abs Int) 0 3]
    Divisor [2 3 -2 (inc Nat) (inc (count Seq)) Int]
    Bool [(= Any Any) (writ.prove.term/same Any Any) (contains? Map Any) (some (hash-set Any Any) Seq)
          (every? pos? Ints) (not-any? nil? Seq) (nil? Any) (< Int Int) (> Int Int)
          (<= Int Int Int) (>= Int Int) (neg? Int) (odd? Int) (= (set Seq) (set Seq)) (boolean Any)
          (let [f (complement pos?)] (f Int)) (= (disj (set Seq) Any) (set Seq))
          (= (disj (hash-set Any) Any) #{})
          (= (name :a) (name "a")) (= (keyword "a" "b") (keyword "a/b"))
          (= (get-in {:a {:b 1}} [:a :b]) (get-in (hash-map :a {:b 1}) [:a :b] nil))]
    Ints [(map inc Ints) (filterv pos? Ints) (range Int) (vector Int Int) (sort Ints) (rest Ints) (repeat 2 Int)
          (cons Int Ints) (map (fn [e] (rem e 3)) Ints) (map (fn [i] (mod i 2)) (range 3)) (mapcat vector Ints)
          (map (comp inc inc) Ints) (filterv (complement pos?) Ints) (butlast Ints)
          (sort-by identity Ints) (sort-by inc < Ints) (map-indexed + Ints)
          (subvec (vec Ints) 0) (let [v (vec Ints)] (if (<= 1 (count v)) (subvec v 0 1) v))
          (into (list) Ints) (into (vec Ints) (map inc) Ints) (into (vec Ints) (comp (filter pos?) (map inc)) Ints)
          (let [v Ints] (map (fn [i] (nth v i)) (range (count v))))]
    Seq [Ints (distinct Seq) (reverse Seq) (butlast Seq) (keys Map) (vals Map) (concat Seq Seq) (conj Seq Any) (list Any)
         (mapv vector Seq) (take Int Seq) (drop Int Seq) (seq Map) (hash-set-of Seq)
         (map key Map) (map val Map) (map-indexed vector Seq) (sort-by (comp str key) Map)
         (let [v (vec Seq)] (subvec v 0 (count v))) (into nil Seq) (into #{} Seq)]
    Map [(assoc (hash-map :a 1) Any Any) (assoc {} Any Any) (assoc Map Any Any)
         (dissoc (hash-map :a 1) Any) (dissoc {} :a) (dissoc Map Any)
         (merge (hash-map :a 1) {:b 2}) (merge {} {:a 1}) (merge Map Map)
         (hash-map Any Any) (array-map Any Any)
         (assoc-in (hash-map :a 1) [:a] Any) (assoc-in {} [:a :b] Int) (assoc-in nil [:a :b] Any)
         (update (hash-map :a Int) :a (fn [v] (if v v 0))) (update {:a 1} :a + Int)
         (update-in (hash-map :a {:b Int}) [:a :b] (fn [v] (if v v 0))) (update-in {:a {:b 1}} [:a :b] inc)
         (merge-with (fn [a b] b) (hash-map :a 1) {:b 2}) (merge-with + {:a 1} {:a Int :b 2})
         (zipmap Seq Seq) (into {} Map) (into {} (filter (comp some? val)) Map)]})

(def ^:private kinds-of-variable
  {'Int '[Nat Int] 'Nat '[Nat] 'Divisor '[] 'Bool '[Bool]
   'Ints ['(Vec Nat) '(Vec Int) (list ::ty/Seq 'Nat) (list ::ty/Seq 'Int)]
   'Seq ['(Vec Nat) '(Vec Int) (list ::ty/Seq 'Nat) (list ::ty/Seq 'Int) '(List Nat) '(Vec Any)
         (list ::ty/Seq 'Any) '(List Any) '(Vec Keyword) '(Set Nat) '(Set Keyword)]
   'Map '[(Map Keyword Nat) (Map Any Any) (Map Keyword (Map Keyword Nat)) {:a Nat :b (Vec Nat)} {:a {:b Nat} :c Nat}]})

(defn- pick [random xs] (nth (vec xs) (.nextInt random (count xs))))
(defn- chance? [random n of] (< (.nextInt random of) n))

(declare any-form)

(defn- shaped-form
  "A form of a kind, over variables types, at most depth calls deep."
  [random types kind depth]
  (let [vars (for [[x ty] types :when (some #{ty} (kinds-of-variable kind))] x)]
    (cond (= 'Any kind) (any-form random (max 0 (dec depth)))
          (and (seq vars) (or (<= depth 0) (chance? random 2 5))) (pick random vars)
          (<= depth 0) ({'Int 2 'Nat 1 'Divisor 2 'Bool true 'Ints '[1 0] 'Seq '[:a] 'Map '{:a 1}} kind)
          :else (walk/postwalk #(cond (= 'hash-set-of %) 'identity
                                      (or (= 'Any %) (contains? shaped %)) (shaped-form random types % (dec depth))
                                      :else %)
                               (pick random (shaped kind))))))

(defn- any-form
  "A form of any core fn at any arguments, at most depth calls deep."
  [random depth]
  (let [arg #(any-form random (dec depth))
        call (fn [[f n]] (apply list f (repeatedly n arg)))]
    (if (or (zero? depth) (chance? random 3 10))
      (if (chance? random 7 10) (pick random '[x y z]) (pick random literals))
      (let [k (.nextInt random 100)]
        (cond (< k 58) (let [[f ns] (pick random core-arities)] (call [f (pick random ns)]))
              (< k 74) (list (pick random over-each) (pick random element-fns) (arg))
              (< k 80) (list 'reduce (pick random folding-fns) (arg) (arg))
              (< k 83) (list 'apply (pick random '[+ * max min <]) (arg))
              (< k 92) (list 'if (arg) (arg) (arg))
              :else (call (pick random fn-arities)))))))

(defn- some-types
  "Types for x, y and z: every other time ones a form of numbers and lists
  can use."
  [random i]
  (zipmap '[x y z] (if (even? i)
                     [(pick random '[Nat Int])
                      (pick random ['(Vec Nat) '(Vec Int) (list ::ty/Seq 'Nat) '(List Nat) '(Maybe (Vec Nat))])
                      (pick random (keys samples))]
                     (repeatedly 3 #(pick random (keys samples))))))

;; --- asking and running --------------------------------------------------------------

(def ^:private known
  (let [[defs own] (prover/definitions [[(ns-name host) fns]])]
    {:defs defs :own own :tenv tenv :return-cache (atom [])}))

(defn- term-of
  "form as a term, or nil when the prover does not read it."
  [form]
  (try (let [goal (first (:goals (sc/goal (tr/context (:own known)) '[x y z] (list '= :it form))))]
         (when (some #{[:lit :it]} goal)
           (first (remove #{[:lit :it]} (drop 2 goal)))))
       (catch clojure.lang.ExceptionInfo _ nil)))

(defn- of-type?
  "Is v a value of type ty?"
  [ty v]
  (let [[h a b] (when (seq? ty) ty)
        elements? #(and (sequential? v) (every? (partial of-type? a) v))]
    (cond (map? ty) (and (map? v) (every? (fn [[k t]] (and (contains? v k) (of-type? t (get v k)))) ty))
          (contains? tenv ty) (and (vector? v)
                                   (some (fn [[c {:keys [fields]}]]
                                           (and (= (keyword (str c)) (first v)) (= (count fields) (dec (count v)))
                                                (every? true? (map of-type? fields (rest v)))))
                                         (get-in tenv [ty :ctors])))
          :else (case (or h ty)
                  Any true, None false, Nil (nil? v)
                  Nat (and (integer? v) (<= 0 v)), Int (integer? v), Bool (boolean? v)
                  Keyword (keyword? v), String (string? v), Symbol (symbol? v)
                  Maybe (or (nil? v) (of-type? a v))
                  Vec (and (vector? v) (elements?))
                  ::ty/Seq (elements?)
                  List (or (nil? v) (elements?))
                  ::ty/Ne (or (nil? v) (and (elements?) (boolean (seq v))))
                  Set (and (set? v) (every? (partial of-type? a) v))
                  ::ty/HashSet (and (set? v) (not (sorted? v)) (every? (partial of-type? a) v))
                  Map (and (map? v) (every? (fn [[k x]] (and (of-type? a k) (of-type? b x))) v))
                  ::ty/HashMap (and (map? v) (not (sorted? v))
                                    (every? (fn [[k x]] (and (of-type? a k) (of-type? b x))) v))
                  ::ty/Entry (and (map-entry? v) (of-type? a (key v)) (of-type? b (val v)))
                  Tuple (and (sequential? v) (= (count v) (count (rest ty)))
                             (every? true? (map of-type? (rest ty) v)))))))

(defn- as-fn
  "form as a fn of x, y and z.  Jolt compiles no form in which some call
  throws whatever runs, in a branch never taken too: such a one is run as
  its term."
  [form term]
  (try (eval (list 'fn '[x y z] (named form)))
       (catch clojure.lang.ExceptionInfo _
         (fn [& vs] (t/evaluate term (zipmap '[x y z] vs))))))

(defn- run
  "[value] of form at values vs, all it holds read, or the throw's message."
  [f vs]
  (try (let [v (apply f vs)] (pr-str v) [v])
       (catch Throwable e (str (ex-message e)))))

(defn- draw
  ([random types] (draw random types samples))
  ([random types pool] (mapv #(pick random (pool (types %))) '[x y z])))

(defn- wrong-claim
  "What is wrong with the check's answer for form, or nil: that it returns,
  when returns, and that its value is of type ty."
  [random {:keys [form term types returns ty pool] :or {pool samples}}]
  (let [f (as-fn form term)]
    (some (fn [vs]
            (let [r (run f vs)]
              (cond (and returns (string? r)) [form types vs :throws r]
                    (and (vector? r) (not (of-type? ty (first r)))) [form types vs :type ty :value r])))
          (repeatedly 12 #(draw random types pool)))))

(defn- core-calls
  "The core fns form calls, or passes to one."
  [form]
  (into (if (some #(and (seq? %) (contains? '#{let do} (first %))) (tree-seq coll? seq form))
          '#{writ.prove.term/strict} #{})
        (filter #(contains? core/returning %))
        (flatten (walk/postwalk #(if (or (map? %) (set? %)) (vec %) %) form))))

(defn- fuzz-alone
  "n random forms asked about on their own: {:wrong [..] :accepted {f n}}."
  [seed n]
  (let [random (java.util.Random. seed)]
    (reduce (fn [acc i]
              (let [types (some-types random i)
                    form (if (chance? random 1 2)
                           (any-form random (pick random [1 2 2 3]))
                           (shaped-form random types (pick random '[Int Bool Ints Seq Map]) (pick random [2 3])))
                    term (term-of (named form))
                    ctx (rw/context (assoc known :types types))
                    returns (and term (returns/goal-returns? ctx #{} term))
                    ty (if term
                         (try (infer/type-of (asking/start (returns/contracts-only ctx) nil) term)
                              (catch clojure.lang.ExceptionInfo e
                                (if (::rw/fuel (ex-data e)) 'Any (throw e))))
                         'Any)
                    ;; down never ends below 0, and there has a type all the same
                    ends (or returns (not-any? #(and (symbol? %) (= "down" (name %)))
                                               (flatten (walk/postwalk #(if (map? %) (vec %) %) form))))
                    wrong (when (and ends (or returns (not= 'Any ty)))
                            (wrong-claim random {:form form :term term :types types :returns returns :ty ty}))]
                (cond-> acc
                  wrong (update :wrong conj wrong)
                  returns (update :accepted #(merge-with + % (zipmap (core-calls form) (repeat 1)))))))
            {:wrong [] :accepted {}} (range n))))

;; --- where another term ran ------------------------------------------------------------

(def ^:private lazy
  "Forms that put off the work of a part, Q, that may throw."
  '[(count (map inc Q)) (every? pos? (filter pos? Q)) (some pos? (map inc Q)) (first (map first Q))
    (every? some? (map first Q)) (empty? (filter pos? Q)) (reduce + 0 (map inc Q)) (nil? (seq (map inc Q)))
    (= Q (map inc Q)) (some (hash-set 1) (map inc Q))])

(defn- part-of
  "A call in form that is under no fn, or form."
  [random form]
  (let [call? #(and (seq? %) (not= 'fn (first %)))]
    (if (call? form)
      (pick random (or (seq (filter #(and (call? %) (not-any? '#{a e} (flatten [%]))) (tree-seq call? seq form)))
                       [form]))
      form)))

(defn- over
  "A form over a part of form."
  [random form]
  (let [part (part-of random form)]
    (case (.nextInt random 6)
      0 part
      1 (list '= 1 part)
      2 (list (pick random '[count first inc seq not vec]) part)
      3 (list 'if part (any-form random 1) (pick random '[1 x y]))
      4 (list 'if (pick random '[x y]) part 1)
      5 (list (pick random '[+ = vector]) part (any-form random 1)))))

(defn- through-fns
  "form with some of its calls made through fns that make them."
  [random form]
  (walk/postwalk (fn [x]
                   (let [through (when (and (seq? x) (= 3 (count x)))
                                   ('{[map inc] mapped [map first] firsts [filter pos?] kept} (vec (take 2 x))))]
                     (cond (and through (chance? random 2 3)) (list through (last x))
                           (and (seq? x) (not= 'fn (first x)) (chance? random 1 18)) (list 'snd (any-form random 1) x)
                           :else x)))
                 form))

(defn- fuzz-given
  "n random pairs of forms, the second asked about where the first ran:
  {:wrong [..] :accepted n}, counting those that ask for the first."
  [seed n]
  (let [random (java.util.Random. seed)]
    (reduce (fn [acc i]
              (let [types (some-types random i)
                    ran (if (zero? (mod i 3))
                          (walk/postwalk-replace {'Q (any-form random 1)} (pick random lazy))
                          (any-form random (pick random [2 2 3])))
                    form (through-fns random (if (zero? (mod i 6)) ran (over random ran)))
                    [ran-term term] (map (comp term-of named) [ran form])
                    ctx (rw/context (assoc known :types types))
                    x (when (and ran-term term)
                        (try (rw/normalize ctx ran-term)
                             (catch clojure.lang.ExceptionInfo e (when-not (::rw/fuel (ex-data e)) (throw e)))))
                    ends (or (not-any? #(and (symbol? %) (= "down" (name %)))
                                       (flatten (walk/postwalk #(if (or (map? %) (set? %)) (vec %) %) ran)))
                             (and ran-term (returns/goal-returns? ctx #{} ran-term)))]
                (if (and ends x (not= [:bottom] x) (returns/instance-returns? ctx x term)
                         (not (returns/instance-returns? ctx [:lit true] term)))
                  (let [f (as-fn ran ran-term), g (as-fn form term)
                        wrong (some (fn [vs]
                                      (when (try (apply f vs) true (catch Throwable _ false))
                                        (let [r (run g vs)] (when (string? r) [ran form types vs r]))))
                                    (repeatedly 20 #(draw random types)))]
                    (cond-> (update acc :accepted inc) wrong (update :wrong conj wrong)))
                  acc)))
            {:wrong [] :accepted 0} (range n))))

(def ^:private pr317-core-fns
  '#{assoc-in bit-shift-left bit-shift-right butlast comp complement disj get-in
     into key keyword map-indexed merge-with name sort-by subvec update update-in val zipmap})

(def ^:private sorted-checked-core-fns
  (into pr317-core-fns '[get contains? conj assoc dissoc merge = not= writ.prove.term/same]))

(def ^:private sorted-shaped-forms
  '[(get x :a) (get y 1) (get z :a) (get z :a 0) (get {:a 1} :a) (get (hash-map :a 1) :a 0)
    (get #{1 2} 1) (get (hash-set 1 2) 1) (map-indexed (fn [i m] (:a m)) [z])
    (map-indexed (fn [i m] (:a m)) [{:a 1}])
    (contains? x :a) (contains? y 1) (contains? z :a) (contains? {:a 1} :a)
    (contains? (hash-map :a 1) :a) (contains? #{1 2} 1) (contains? (hash-set 1 2) 1)
    (assoc z :a 1) (assoc x :a 1) (assoc {} :a 1) (assoc (hash-map :a 1) :b 2) (assoc nil :a 1)
    (map-indexed (fn [i m] (assoc m :a 1)) [z]) (map-indexed (fn [i m] (assoc m :a 1)) [{}])
    (dissoc z :a) (dissoc x :a) (dissoc z) (dissoc {:a 1} :a) (dissoc (hash-map :a 1) :a) (dissoc nil :a)
    (map-indexed (fn [i m] (dissoc m :a)) [z]) (map-indexed (fn [i m] (dissoc m :a)) [{}])
    (merge z {:a 1}) (merge nil z {:a 1}) (merge {:a 1} z) (merge z) (merge)
    (merge {} {:a 1}) (merge (hash-map :a 1) {:b 2}) (merge nil {:a 1})
    (map-indexed (fn [i m] (merge m {:a 1})) [z]) (map-indexed (fn [i m] (merge m {:a 1})) [{}])
    (conj x 1) (conj y 1) (conj z [:a 1]) (conj #{1} 2) (conj (hash-set 1) 2) (conj [1] 2)
    (disj x :a) (disj y 1) (disj z :a) (disj (set y) :a) (disj (hash-set 1 2) 1) (disj #{:a} :b)
    (into x [1]) (into y [1]) (into z [[:a 1]]) (into [] z) (into [] y) (into {} z) (into #{} y) (into (hash-set) y)
    (into (set y) y) (into (zipmap y y) z) (into {} (filter (comp some? val)) z)
    (into (vec y) (map inc) y) (into (vec y) (comp (filter pos?) (map inc)) y)
    (update z :a (fn [v] (if v v 0))) (update {:a 1} :a + 2) (update (hash-map :a 1) :a inc)
    (update (zipmap [:a] [1]) :a (fn [v] (if v v 0)))
    (assoc-in z [:a] 1) (assoc-in z [] 1) (assoc-in {:a z} [:a :b] 1) (assoc-in {:a z} [:a] 1)
    (assoc-in {:a {:b 1}} [:a :b] 2) (assoc-in {} [:a :b] 1) (assoc-in nil [:a :b] 1)
    (update-in z [:a] (fn [v] (if v v 0))) (update-in z [] identity) (update-in {:a z} [:a :b] identity)
    (update-in {:a {:b 1}} [:a :b] inc) (update-in (hash-map :a {:b 1}) [:a :b] (fn [v] (if v v 0)))
    (get-in z [:a]) (get-in z [:a :b] 0) (get-in z []) (get-in z nil) (get-in {:a z} [:a :b])
    (get-in {:a z} [:a]) (get-in {:a {:b 1}} [:a :b]) (get-in (hash-map :a 1) [:a] 0) (get-in x [:a] 0)
    (merge-with + z z) (merge-with + nil z {:a 1}) (merge-with + z) (merge-with + {:a 1} {:a 2})
    (merge-with 0 {} z) (merge-with 0 {} {:a 1}) (merge-with (fn [a b] "s") {} z)
    (merge-with (fn [a b] b) {} z) (merge-with (fn [a b] b) (hash-map :a 1) z)
    (merge-with + (hash-map :a 1) (hash-map :b 2))
    (map :a [z]) (map :a [{:a 1}]) (map key z) (map val z) (butlast z) (zipmap y z)
    (map-indexed vector z) (sort-by (comp str key) z) (subvec (vec y) 0)
    (keyword "a" "b") (name :a) (let [f (comp inc dec)] (f 1)) (let [f (complement pos?)] (f 1))
    (bit-shift-left 1 2) (bit-shift-right 8 1)
    (get (array-map {:a 1} 0) z) (get (array-map {1 2} 0) z) (get (hash-map {:a 1} 0) z)
    (get (hash-set {:a 1}) z) (get [1 2] z)
    (contains? (hash-map {:a 1} 0) z) (contains? (hash-map {1 2} 0) z)
    (assoc (hash-map {:a 1} 0) z 1) (assoc (array-map {1 2} 0) z 1)
    (dissoc (hash-map {:a 1} 0) z) (dissoc (array-map {1 2} 0) z)
    (disj (hash-set {:a 1}) z) (conj (hash-set {:a 1}) z)
    (update (hash-map {:a 1} 0) z identity)
    (get-in (hash-map {:a 1} 0) [z]) (assoc-in (hash-map {:a 1} 0) [z] 1)
    (update-in (hash-map {:a 1} 0) [z] identity)
    (merge (hash-map {:a 1} 0) (hash-map z 1))
    (merge-with + (hash-map {:a 1} 0) (hash-map z 1))
    (hash-map {:a 1} 0 z 1) (array-map {1 2} 0 z 1) (hash-set {:a 1} z)
    (zipmap [{:a 1} z] [0 1]) (zipmap [{1 2} z] [0 1])
    (distinct [{:a 1} z]) (set [{:a 1} z])
    (into (hash-map {:a 1} 0) [[z 1]]) (into (hash-set {:a 1}) [z])
    (into [] (distinct) [{:a 1} z]) (some (hash-set {:a 1}) [z])
    (map-indexed (fn [i k] (get (array-map {:a 1} 0) k)) [z])
    (= {:a 1} z) (= {1 2} z) (not= {:a 1} z) (writ.prove.term/same {:a 1} z)
    (merge-with = {:a {1 2}} {:a z}) (merge-with not= {:a {1 2}} {:a z})
    (merge-with (fn [a b] (writ.prove.term/same a b)) {:a {1 2}} {:a z})
    (merge-with = {:a 1} {:a z}) (merge-with = {:a {1 2}} {:a {3 4}})
    (= 1 z) (not= :a z) (writ.prove.term/same nil z)
    (= {:a 1} {:a 1}) (not= [1 2] [1 3]) (writ.prove.term/same [1 2] [1 2])])

(def ^:private sorted-element-fns
  (vec (remove #{'down} element-fns)))

(defn- sorted-any-form [random depth]
  (let [arg #(sorted-any-form random (dec depth))
        call (fn [[f n]] (apply list f (repeatedly n arg)))]
    (if (or (zero? depth) (chance? random 3 10))
      (if (chance? random 7 10) (pick random '[x y z]) (pick random literals))
      (let [k (.nextInt random 100)]
        (cond (< k 65) (let [[f ns] (pick random core-arities)] (call [f (pick random ns)]))
              (< k 85) (list (pick random over-each) (pick random sorted-element-fns) (arg))
              :else (list 'if (arg) (arg) (arg)))))))

(defn- fuzz-sorted
  "n forms evaluated against sorted-samples (including concrete sorted-set
  and sorted-map values for Set/Map/record/Any types)."
  [seed n]
  (let [random (java.util.Random. seed)
        coll-types '[(Set Nat) (Set Keyword) (Map Keyword Nat) (Map Any Any) (Map Keyword (Maybe Int))
                     (Map Keyword (Map Keyword Nat)) {:a Nat :b (Vec Nat)} {:a (Maybe Nat)}
                     {:a {:b Nat} :c Nat} Any (Vec Nat) (Vec Int)]]
    (reduce (fn [acc i]
              (let [types (zipmap '[x y z] (if (even? i)
                                             [(pick random coll-types) (pick random coll-types) (pick random coll-types)]
                                             (repeatedly 3 #(pick random (keys sorted-samples)))))
                    form (if (chance? random 1 2)
                           (sorted-any-form random (pick random [1 2 2]))
                           (pick random sorted-shaped-forms))
                    term (term-of (named form))
                    ctx (rw/context (assoc known :types types))
                    returns (and term (returns/goal-returns? ctx #{} term))
                    ty (if term
                         (try (infer/type-of (asking/start (returns/contracts-only ctx) nil) term)
                              (catch clojure.lang.ExceptionInfo e
                                (if (::rw/fuel (ex-data e)) 'Any (throw e))))
                         'Any)
                    wrong (when (and term (or returns (not= 'Any ty)))
                            (wrong-claim random {:form form :term term :types types
                                                 :returns returns :ty ty :pool sorted-samples}))]
                (cond-> acc
                  wrong (update :wrong conj wrong)
                  returns (update :accepted #(merge-with + % (zipmap (core-calls form) (repeat 1)))))))
            {:wrong [] :accepted {}} (range n))))

(deftest a-term-said-to-return-does-and-its-value-is-of-its-type
  (let [{:keys [wrong accepted]} (fuzz-alone 61 10000)]
    (is (= [] (take 5 wrong)))
    (testing "and each core fn the check knows is held to that"
      (is (= [] (sort (remove #(<= 5 (get accepted % 0)) (keys core/returning))))))))

(deftest new-core-fns-never-falsely-accept-sorted-collections
  (let [{:keys [wrong accepted]} (fuzz-sorted 63 6000)]
    (is (= [] (take 5 wrong)))
    (testing "all 20 PR #317 core fns plus get, contains?, conj, assoc, dissoc, and merge remain non-vacuously accepted alongside sorted samples"
      (is (= [] (sort (remove #(<= 5 (get accepted % 0)) sorted-checked-core-fns)))))))

(deftest a-term-said-to-return-where-another-ran-does
  (let [{:keys [wrong accepted]} (fuzz-given 62 6000)]
    (is (= [] (take 5 wrong)))
    (is (<= 100 accepted))))
