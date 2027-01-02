(ns writ.prove.rewrite
  "Rewriting terms to normal form.

  Every rule is an equation about clojure.core that holds whenever its
  left side returns a value: rewriting never changes what a term that
  returns evaluates to.  That is Typed Clojure's notion of soundness
  (well-typed code returns a value of its type, or throws), and writ's
  law checking catches the throwing cases by running every proved law.

  Structural rules are pattern -> template pairs: a left side's pattern
  variables are bound by matching it against a term, and the right side
  is built from them.  The rest are computed: literals, equality, and integer
  arithmetic, which is kept in a linear normal form so that + is
  associative and commutative only where it truly is -- on integers,
  never on floats.  `self-test` checks every pattern rule against the
  runtime with test.check.

  The structural rules are in writ.prove.rewrite.rules, linear arithmetic
  in writ.prove.rewrite.linear, what is known of a term in
  writ.prove.rewrite.known, the rules for maps in writ.prove.rewrite.maps
  and what a lazy seq no one has read yet may do in
  writ.prove.rewrite.lazy; the public vars they hold are named here too."
  (:require [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [writ.prove.rewrite.known :as k
             :refer [int-elems? data-type-of-term data-field-type term-type tuple-part-type
                     lin-of all-int? fixed-int all-num-lits? equality ih-rewrite
                     index-rules lemma-rewrite boolean-term? boolean-valued?]]
            [writ.prove.rewrite.lazy :refer [count-of-map seq-maker? over-unread-if]]
            [writ.prove.rewrite.linear :as lin :refer [lin+ lin* lin-neg-canon]]
            [writ.prove.rewrite.maps :refer [exact-key? map-rule]]
            [writ.prove.rewrite.rules :as rules
             :refer [rule-key indexed apply-patterns sample-fns gen-int gen-value realize returns]]
            [writ.prove.term :as t :refer [head]]
            [writ.work :as work]))

;; --- the public vars of the namespaces this one is split into --------------------

(def pattern-rules rules/pattern-rules)
(def match-rule rules/match-rule)
(def check-rule rules/check-rule)
(def self-test rules/self-test)
(def lin->term lin/lin->term)
(def record-type? k/record-type?)
(def int-term? k/int-term?)
(def nat-term? k/nat-term?)
(def decide-le k/decide-le)
(def decide-ieq k/decide-ieq)
(def decide k/decide)
(def truthiness k/truthiness)
(def float-free? k/float-free?)
(def has-type? k/has-type?)
(def match-term k/match-term)
(def inert-rule? k/inert-rule?)
(def asked-limit k/asked-limit)

;; --- computed rules --------------------------------------------------------------

(defn- insert-sorted
  "A fn value inserting x into a sorted list s of integers: the elements
  below x, then x, then the elements above it -- or at and above it, when
  duplicates are kept."
  [above]
  [:fn '[s x] [:call 'concat
               [:call 'filter [:fn '[y] [:call '< 'y 'x]] 's]
               [:call 'list 'x]
               [:call 'filter [:fn '[y] [:call above 'y 'x]] 's]]])

(defn sort-model
  "(sort xs) and (sort (distinct xs)) on a list of integers, as a fold
  inserting each element into the sorted list so far.  Only on integers:
  two equal integers are the same value, so where an equal element goes
  does not matter, and < orders them totally.  nil when xs is not known
  to hold integers."
  [ctx a]
  (let [dedup? (and (= :call (head a)) (= 'distinct (second a)) (= 3 (count a)))
        xs (if dedup? (nth a 2) a)]
    (when (int-elems? ctx xs)
      [:call 'reduce (insert-sorted (if dedup? '> '>=)) [:sq t/enil] xs])))

(defn- le [ctx a b]
  [:le (lin->term (lin+ (lin-of ctx b) (lin* -1 (lin-of ctx a))))])

(defn- lt [ctx a b]
  [:le (lin->term (lin+ (lin+ (lin-of ctx b) (lin* -1 (lin-of ctx a))) {:c -1 :m {}}))])

(declare seq-value?)

(defn- nth-rule [ctx v i d]
  (let [miss (if (= ::none d) [:bottom] d)]
    (cond
      (= :nil (head v)) (if (= ::none d) [:nil] d)
      ;; nth of nil is nil at a negative index too, so v is not to be nil
      (neg? i) (when (seq-value? ctx v) miss)
      (= :sq (head v))
      (let [e (second v)]
        (case (head e)
          :enil miss
          :econs (if (zero? i) (nth e 1)
                     (if (= ::none d)
                       [:call 'nth [:sq (nth e 2)] [:lit (dec i)]]
                       [:call 'nth [:sq (nth e 2)] [:lit (dec i)] d]))
          :elems (if (= ::none d)
                   [:call 'nth (second e) [:lit i]]
                   [:call 'nth (second e) [:lit i] d])
          nil))
      :else nil)))

(defn- reduced-free?
  "Can fn value f never return a `reduced`?  Then reduce runs it over the
  whole collection.  A core fn value can't (reduced itself is outside the
  model), nor can a fn literal whose calls reach only definitions the
  prover read, since none of those can call reduced either.  A call of an
  unknown fn value could."
  ([ctx f] (reduced-free? ctx f #{}))
  ([ctx f seen]
   (case (head f)
     :cfn (not (contains? '#{reduced ensure-reduced} (second f)))
     :fn (every? (fn [x]
                   (case (head x)
                     :ap (reduced-free? ctx (second x) seen)
                     :app (let [q (second x) d (get-in ctx [:defs q])]
                            (or (contains? seen q)
                                (and (:params d) (reduced-free? ctx [:fn (:params d) (:body d)]
                                                                (conj seen q)))))
                     true))
                 (t/subterms (nth f 2)))
     false)))

(defn- reduce-rule
  "(reduce f init coll), one step: an empty coll gives init, a head
  goes into the accumulator, and concatenated colls fold one after the
  other."
  [ctx f init coll]
  (let [e (when (= :sq (head coll)) (second coll))]
    (cond
      (= :nil (head coll)) init
      (= :enil (head e)) init
      (not (reduced-free? ctx f)) nil
      (= :econs (head e)) [:call 'reduce f [:ap f init (nth e 1)] [:sq (nth e 2)]]
      (= :eapp (head e)) [:call 'reduce f [:call 'reduce f init [:sq (nth e 1)]] [:sq (nth e 2)]]
      (= :elems (head e)) [:call 'reduce f init (second e)]
      :else nil)))

(def ^:private pure-fns
  "clojure.core fns that compute a value from plain data and nothing else,
  so a call of one on closed values is its value."
  '#{sort distinct reverse hash-set set sort-by count vec str name keyword
     subs frequencies max min abs quot mod rem inc dec + - * nth first second
     last rest butlast take drop concat interpose})

(defn- closed-value
  "The Clojure value of a closed term built from literals, or ::none."
  [x]
  (case (head x)
    :lit (second x)
    :nil nil
    :sq (let [vs (loop [e (second x), out []]
                   (case (head e)
                     :enil out
                     :econs (let [v (closed-value (nth e 1))] (if (= ::none v) nil (recur (nth e 2) (conj out v))))
                     nil))]
          (cond (nil? vs) ::none
                (= :vector (t/sq-kind x)) vs
                :else (apply list vs)))
    :call (if (= 'hash-set (second x))
            (let [vs (map closed-value (drop 2 x))] (if (some #{::none} vs) ::none (set vs)))
            ::none)
    ::none))

(defn- value-term
  "The term for a plain value: a literal, a sequential or a set of them."
  [v]
  ;; a closed sequential of unknown kind is computed as a list, so only a
  ;; vector's kind is known from its value
  (cond (sequential? v) (let [ts (map value-term v)]
                          (when (every? some? ts) (if (vector? v) (t/seq-term ts :vector) (t/seq-term ts))))
        (set? v) (let [ts (map value-term (t/sort-printed v))] (when (every? some? ts) (into [:call 'hash-set] ts)))
        (or (map? v) (fn? v)) nil
        :else (t/lit v)))

(defn- ground-call
  "A pure core fn applied to closed values, computed: the code is pure,
  so running it is its meaning.  nil when it is not closed or throws."
  [x]
  (when (and (= :call (head x)) (contains? pure-fns (second x))
             ;; str prints a vector as [..] and a seq as (..): it is
             ;; computed only when every sequential's kind is known
             (or (not= 'str (second x))
                 (not-any? #(and (= :sq (head %)) (nil? (t/sq-kind %))) (t/subterms x))))
    (let [vs (map closed-value (drop 2 x))]
      (when (not-any? #{::none} vs)
        (try (value-term (let [r (apply @(resolve (symbol "clojure.core" (name (second x)))) vs)]
                           (if (seq? r) (doall r) r)))
             (catch Throwable _ nil))))))

(defn- sequential-term?
  "Is term t known to be sequential, never a map, a set or a string,
  where nth reads something other than its elements in order: a seq
  term, the value of a fn that always gives one, or a variable or
  element typed (Vec T) or (List T).  A (List T) may be nil; a pipeline
  over nil is empty, so nth of it throws, and a rule need only agree
  where its left side returns."
  [ctx t]
  (or (= :sq (head t))
      (and (= :call (head t))
           (contains? '#{map mapv filter filterv range vec take drop reverse concat keep mapcat
                         sort sort-by distinct repeat map-indexed remove butlast subvec}
                      (second t)))
      (let [ty (term-type ctx t)]
        (or (and (seq? ty) (contains? '#{Vec List} (first ty)))
            (and (map? ty) (contains? ty :writ/elems))))))

(defn seq-value?
  "Is term t a sequence or a vector, and never nil: a seq term, the value
  of a fn that always gives one, or a term typed (Vec T)?  Two such
  values are = exactly when they have the same count and = elements at
  each index; nil is = to neither, though it has their count when empty."
  [ctx t]
  (or (= :sq (head t))
      (and (= :call (head t))
           (contains? '#{map mapv filter filterv range vec take drop reverse concat keep mapcat
                         sort sort-by distinct repeat map-indexed remove subvec}
                      (second t)))
      (let [ty (term-type ctx t)] (and (seq? ty) (= 'Vec (first ty))))))

(declare normalize)

;; Each rule for a call of a core fn takes the context, the fn and the
;; call's arguments, and gives a rewrite of the call or nil.

(defn- sum-rule [ctx _ args]
  (cond (all-num-lits? args) [:lit (apply + (map second args))]
        (all-int? ctx args) (lin->term (reduce lin+ {:c 0 :m {}} (map #(lin-of ctx %) args)))
        ;; (+ x) is x for a number x; an arithmetic call gives one or throws
        (and (= 1 (count args)) (= :call (head (first args)))
             (contains? '#{+ - * inc dec} (second (first args))))
        (first args)
        :else nil))

(defn- difference-rule [ctx _ args]
  (let [[a] args]
    (cond (all-num-lits? args) [:lit (apply - (map second args))]
          (and (pos? (count args)) (all-int? ctx args))
          (lin->term (if (= 1 (count args))
                       (lin* -1 (lin-of ctx a))
                       (reduce lin+ (lin-of ctx a) (map #(lin* -1 (lin-of ctx %)) (rest args)))))
          :else nil)))

(defn- inc-dec-rule [ctx f [a :as args]]
  (let [[op k] (if (= 'inc f) [inc 1] [dec -1])]
    (cond (all-num-lits? args) [:lit (op (second a))]
          (int-term? ctx a) (lin->term (lin+ (lin-of ctx a) {:c k :m {}}))
          :else nil)))

(defn- product-rule [ctx _ args]
  (cond (all-num-lits? args) [:lit (apply * (map second args))]
        (and (all-int? ctx args) (<= (count (remove t/int-lit? args)) 1))
        (let [k (apply * (map second (filter t/int-lit? args)))
              v (first (remove t/int-lit? args))]
          (lin->term (if v (lin* k (lin-of ctx v)) {:c k :m {}})))
        ;; a factor the facts pin, put in: (* n x) where n is 1
        (and (all-int? ctx args) (some #(fixed-int ctx %) (remove t/int-lit? args)))
        (into [:call '*] (map #(if-let [v (and (not (t/int-lit? %)) (fixed-int ctx %))] [:lit v] %) args))
        :else nil))

(defn- comparison-rule [ctx f [a b :as args]]
  (when (= 2 (count args))
    (cond (all-num-lits? args) [:lit ((resolve f) (second a) (second b))]
          (all-int? ctx args) (case f
                                <= (le ctx a b)
                                < (lt ctx a b)
                                >= (le ctx b a)
                                > (lt ctx b a))
          :else nil)))

(defn- sign-rule [ctx f [a]]
  (when (int-term? ctx a)
    (case f
      zero? [:ieq (lin-neg-canon (lin-of ctx a))]
      pos? (lt ctx [:lit 0] a)
      neg? (lt ctx a [:lit 0]))))

(declare seq-value?)

(defn- elems-of?
  "Is a the elements of b as a sequential, b a seq or a vector, never nil:
  (mapv f xs), [:sq [:elems (map f xs)] :vector], against (map f xs)?"
  [ctx a b]
  (and (= :sq (head a)) (= :elems (head (second a))) (= b (second (second a))) (seq-value? ctx b)))

(defn- fresh-seq?
  "Is term t a call that makes a new lazy seq each time it runs: map,
  filter and the like?  Its value is no other term's very object."
  [t]
  (and (= :call (head t)) (contains? '#{map filter remove keep map-indexed mapcat} (second t))))

(defn- vec-elems
  "x when a is [:sq [:elems x] k], the elements of x, a seq or a vector
  never nil, else nil."
  [ctx a]
  (when (and (= :sq (head a)) (= :elems (head (second a))) (seq-value? ctx (second (second a))))
    (second (second a))))

(defn equal-sides
  "[a b], the sides of (= a b), with a side that is (vec x) read as x
  where = cannot tell them apart (equality-rule): an induction
  hypothesis (= (filterv p t) t) then rewrites the (filter p t) a goal
  holds."
  [ctx a b]
  (let [xa (vec-elems ctx a) xb (vec-elems ctx b)
        apart? (fn [x c] (and (not= x c) (or (fresh-seq? x) (fresh-seq? c))))]
    (cond (and xa (apart? xa b)) [xa b]
          (and xb (apart? xb a)) [a xb]
          :else [a b])))

(defn- equality-rule [ctx _ [a b :as args]]
  (when (= 2 (count args))
    (let [xa (vec-elems ctx a) xb (vec-elems ctx b)
          ;; (vec x) and x are = to c alike: both sequential and never
          ;; nil, the same elements compared in turn; only c being x's very
          ;; object, which = meets first, tells them apart, and a fresh
          ;; lazy seq on either side is no other term's object (writ-c7d.44)
          apart? (fn [x c] (and (not= x c) (or (fresh-seq? x) (fresh-seq? c))))]
      (cond
        (and (or (elems-of? ctx a b) (elems-of? ctx b a))
             (k/reflexive? ctx (if (elems-of? ctx a b) b a)))
        ;; the same elements, = to themselves, whatever the kinds
        [:lit true]
        (and xa (apart? xa b)) [:call '= xa b]
        (and xb (apart? xb a)) [:call '= a xb]
        :else (equality ctx a b)))))

(defn- same-rule
  "writ's same is = with NaN the same as NaN: every value is the same as
  itself, and values that hold no NaN are same when =."
  [ctx _ [a b :as args]]
  (when (= 2 (count args))
    (let [ea (when (= :sq (head a)) (second a)) eb (when (= :sq (head b)) (second b))
          va (closed-value a) vb (closed-value b)]
      (cond
        (or (= a b) (elems-of? ctx a b) (elems-of? ctx b a)) [:lit true]
        (and (not= ::none va) (not= ::none vb)) [:lit (t/same va vb)]
        (and (float-free? ctx a) (float-free? ctx b)) [:call '= a b]
        (and (= :econs (head ea)) (= :econs (head eb)))
        [:if [:call 'writ.prove.term/same (nth ea 1) (nth eb 1)]
         [:call 'writ.prove.term/same [:sq (nth ea 2)] [:sq (nth eb 2)]]
         [:lit false]]
        (and (= :enil (head ea)) (= :enil (head eb))) [:lit true]
        (or (and (= :enil (head ea)) (= :econs (head eb))) (and (= :econs (head ea)) (= :enil (head eb))))
        [:lit false]
        :else nil))))

(defn- extremum-rule
  "max and min are comparisons on integers; with a NaN in, the answer is
  NaN whichever way > goes, so only integers."
  [ctx f [a b :as args]]
  (when (and (= 2 (count args)) (int-term? ctx a) (int-term? ctx b))
    [:if [:call (if (= 'max f) '> '<) a b] a b]))

(defn- not-rule
  "Whether some element is in a set does not depend on their order: a set
  applied never throws, so some cannot stop short of a throw."
  [ctx _ [a]]
  (cond
    (= :le (head a)) [:le (lin->term (lin+ (lin* -1 (lin-of ctx (second a))) {:c -1 :m {}}))]
    (and (= :call (head a)) (= 'some (second a)) (= 4 (count a))
         (= :call (head (nth a 2))) (= 'hash-set (second (nth a 2)))
         (= :call (head (nth a 3))) (= 'reverse (second (nth a 3))) (= 3 (count (nth a 3))))
    [:call 'not [:call 'some (nth a 2) (nth (nth a 3) 2)]]
    :else (let [tr (truthiness ctx a)] (when (some? tr) [:lit (not tr)]))))

(defn- keep-rule
  "(keep (fn [x] (when p v)) xs), v never nil, keeps v for each x p
  takes: the map of v over the filter of p, as a for with :when is."
  [ctx _ args]
  (when (= 2 (count args))
    (let [[f xs] args]
      (when (and (= :fn (head f)) (= 1 (count (second f))) (= :if (head (nth f 2))))
        (let [[_ ps [_ p v w]] f]
          (cond
            (and (= t/tnil w) (true? (truthiness ctx v)))
            [:call 'map [:fn ps v] [:call 'filter [:fn ps p] xs]]
            (and (= t/tnil v) (true? (truthiness ctx w)))
            [:call 'map [:fn ps w] [:call 'filter [:fn ps [:call 'not p]] xs]]
            :else nil))))))

(defn- fn?-rule
  "A fn value is a fn; data is not."
  [ctx _ [a :as args]]
  (when (= 1 (count args))
    (cond (contains? #{:fn :cfn :dfn} (head a)) [:lit true]
          (or (int-term? ctx a) (contains? #{:lit :nil :sq} (head a))
              (and (= :call (head a)) (contains? '#{hash-map array-map hash-set assoc} (second a))))
          [:lit false]
          :else nil)))

(defn- built-map?
  "Is term t a map, never nil: built by hash-map, or an assoc or dissoc
  onto nil or such a map, or typed (Map K V)?  An assoc onto a vector is
  a vector, so an assoc's base must be known."
  [ctx t]
  (or (and (= :call (head t)) (contains? '#{hash-map array-map} (second t)))
      (and (= :call (head t)) (contains? '#{assoc dissoc} (second t)) (<= 3 (count t))
           (or (and (= 'assoc (second t)) (= t/tnil (nth t 2))) (built-map? ctx (nth t 2))))
      (let [ty (term-type ctx t)] (and (seq? ty) (= 'Map (first ty))))))

(defn- not-a-collection?
  "Is term t nil, a scalar, an integer or a fn: never a vector or a map?"
  [ctx t]
  (or (contains? #{:nil :fn :cfn :dfn} (head t))
      (and (= :lit (head t)) (not (coll? (second t))))
      (int-term? ctx t)))

(defn- kind-rule
  "vector?, map? and set? of a value whose kind is known: a sequential of
  known kind, a map built as one, a set, or a value that is no collection.  A
  sequential whose kind is not known -- the rest of a vector, a (List T)
  -- is left undecided."
  [ctx f [a :as args]]
  (when (= 1 (count args))
    (let [k (t/sq-kind a)
          a-set? (and (= :call (head a)) (= 'hash-set (second a)))]
      (case f
        vector? (cond (= :vector k) [:lit true]
                      (= :seq k) [:lit false]
                      (or a-set? (built-map? ctx a) (not-a-collection? ctx a)) [:lit false]
                      :else nil)
        map? (cond (built-map? ctx a) [:lit true]
                   (or (= :sq (head a)) a-set? (not-a-collection? ctx a)) [:lit false]
                   :else nil)
        set? (cond a-set? [:lit true]
                   (or (= :sq (head a)) (built-map? ctx a) (not-a-collection? ctx a)) [:lit false]
                   :else nil)))))

(defn- apply-sum-rule
  "(apply + (cons a E)) of integers is a plus the sum of E: + of integers
  is exact, so the order apply adds in does not matter, as it does for
  doubles.  The pattern rules take a literal list of any numbers."
  [ctx _ [f xs :as args]]
  (when (and (= 2 (count args)) (= [:cfn '+] f) (= :sq (head xs)) (= :econs (head (second xs)))
             (int-term? ctx (nth (second xs) 1)) (int-elems? ctx [:sq (nth (second xs) 2)]))
    [:call '+ (nth (second xs) 1) [:call 'apply f [:sq (nth (second xs) 2)]]]))

(defn- drop-rule
  "(drop n xs) of xs's elements is (drop n xs) for an integer n."
  [ctx _ [n xs :as args]]
  (when (and (= 2 (count args)) (int-term? ctx n) (= :sq (head xs)) (= :elems (head (second xs))))
    [:call 'drop n (second (second xs))]))

(defn- number?-rule
  "An integer is a number, and a seq, nil or a fn is not."
  [ctx _ [a :as args]]
  (when (= 1 (count args))
    (cond (int-term? ctx a) [:lit true]
          (= :lit (head a)) [:lit (number? (second a))]
          (contains? #{:sq :nil :fn :cfn :dfn} (head a)) [:lit false]
          :else nil)))

(defn- nil-test-rule
  "A truthy value is not nil, and a value that is neither nil nor false is
  truthy."
  [ctx f [a :as args]]
  (when (= 1 (count args))
    (let [some?* (= 'some? f)]
      (if (true? (truthiness ctx a))
        [:lit some?*]
        (when (= t/tnil a) [:lit (not some?*)])))))

(defn- concat-rule [_ _ args]
  (if (empty? args)
    [:sq t/enil]
    [:sq (reduce (fn [e v] [:eapp [:elems v] e])
                 [:elems (last args)] (reverse (butlast args)))]))

(defn- first-rule
  "(first (rest x)), how a destructuring reads the second place of a
  variable's data value, vector or list, is (nth x 1 nil): the same value
  for each of them, a constructor of no fields too."
  [ctx _ [a :as args]]
  (when (and (= 1 (count args)) (= :call (head a)) (= 'rest (second a)) (= 3 (count a))
             (let [x (nth a 2)
                   ty (term-type ctx x)]
               (or (and (seq? ty) (contains? '#{Vec List} (first ty)))
                   (and (map? ty) (:writ/elems ty))
                   ;; a data value: a variable of the type, or a call
                   ;; a proved contract says makes one
                   (some? (data-type-of-term ctx x ty)))))
    [:call 'nth (nth a 2) [:lit 1] t/tnil]))

(defn- shift-rule [_ f [a b :as args]]
  (when (and (= 2 (count args)) (t/int-lit? a) (t/int-lit? b) (<= 0 (second b) 62))
    [:lit ((case f bit-shift-left bit-shift-left bit-shift-right bit-shift-right)
           (second a) (second b))]))

(defn- division-rule [_ f [a b :as args]]
  (when (and (= 2 (count args)) (all-num-lits? args) (integer? (second a))
             (integer? (second b)) (not (zero? (second b))))
    [:lit ((case f quot quot mod mod rem rem) (second a) (second b))]))

(defn- integer?-rule [ctx _ [a :as args]]
  (when (= 1 (count args))
    (cond (int-term? ctx a) [:lit true]
          (or (= :nil (head a)) (= :sq (head a))
              (and (t/lit? a) (not (integer? (second a))))) [:lit false]
          :else nil)))

(defn- scalar-type-rule
  "A variable typed Keyword is a keyword: a constructor's field in an
  induction case, (keyword? x-var1)."
  [ctx f [a :as args]]
  (when (and (= 1 (count args))
             (= ('{keyword? Keyword string? String boolean? Bool char? Char symbol? Symbol} f)
                (or (when (symbol? a) (get-in ctx [:types a])) (tuple-part-type ctx a))))
    [:lit true]))

(defn- count-rule
  "How many a pipeline gives, without running its steps: a map gives as
  many as its shortest collection, a range its span, a repeat its count."
  [ctx _ [a :as args]]
  (when (= 1 (count args))
    (let [[_ g & gs] (when (= :call (head a)) a)]
      (cond
        (and (= 'map g) (<= 2 (count gs) 4))
        (count-of-map ctx (rest gs))
        (and (= 'range g) (= 2 (count gs)) (every? #(int-term? ctx %) gs))
        [:call 'max [:call '- (second gs) (first gs)] [:lit 0]]
        (and (= 'repeat g) (= 2 (count gs)) (int-term? ctx (first gs)))
        [:call 'max (first gs) [:lit 0]]
        :else nil))))

(defn- nth-of-pipeline
  "nth of a map, a range or a repeat, and nil when a is none of them: an
  element of a pipeline at any index is the step applied to the elements
  there.  nth of a map, a set or a string throws or reads chars, so each
  collection must be a sequence.  (range lo hi) at i is lo + i: where nth
  returns, i is in range."
  [ctx a b]
  (cond
    (and (= 'map (second a)) (<= 4 (count a) 6)
         (every? #(sequential-term? ctx %) (drop 3 a)))
    (into [:ap (nth a 2)] (map (fn [c] [:call 'nth c b]) (drop 3 a)))
    (and (= 'range (second a)) (= 4 (count a))
         (int-term? ctx b) (int-term? ctx (nth a 2)) (int-term? ctx (nth a 3)))
    [:call '+ (nth a 2) b]
    (and (= 'repeat (second a)) (= 4 (count a)) (int-term? ctx b))
    (nth a 3)
    :else nil))

(defn- default-unread?
  "Is the default of (nth a b d) never reached: the facts put literal
  index b inside a, (nth s 1 nil) where (count s) is 2, or a is a data
  value whose constructor has that field?"
  [ctx a b]
  (and (t/int-lit? b) (<= 0 (second b)) (not= :sq (head a)) (not= :nil (head a))
       (or (true? (truthiness ctx (normalize ctx [:call '< b [:call 'count a]])))
           (some? (data-field-type ctx a (second b) (term-type ctx a))))))

(defn- nth-call-rule [ctx _ [a b :as args]]
  (let [n (count args)]
    (or
     (when (and (= 2 n) (= :call (head a))) (nth-of-pipeline ctx a b))
     (cond
      (and (= 3 n) (default-unread? ctx a b))
      [:call 'nth a b]
      (and (<= 2 n 3) (t/int-lit? b))
      (nth-rule ctx a (second b) (if (= 3 n) (nth args 2) ::none))
      ;; an integer index into a known head: the head at 0, else one less
      ;; into the tail.  At a negative index nth throws, so the test can be
      ;; (<= i 0), and the other case says i >= 1.  With a default it gives
      ;; that there, as it does in the tail at one less
      (and (<= 2 n 3) (int-term? ctx b) (= :sq (head a)) (= :econs (head (second a))))
      (let [[_ h e] (second a)]
        [:if [:call (if (= 3 n) '= '<=) b [:lit 0]] h
         (into [:call 'nth [:sq e] [:call 'dec b]] (drop 2 args))])
      :else nil))))

(defn- subvec-rule
  "(subvec v i j) is j - i elements from i on, on integer indexes, as a
  vector: (subvec [] 0 0) is a vector and (take 0 []) is not, so the
  elements alone would leave vector? and str of it open to the wrong
  answer.  It throws where those would not fit, and a rule holds where
  its left side returns."
  [ctx _ [a b :as args]]
  (when (and (every? #(int-term? ctx %) (rest args)) (<= 2 (count args) 3))
    [:sq [:elems (if (= 2 (count args))
                   [:call 'drop b a]
                   [:call 'take [:call '- (nth args 2) b] [:call 'drop b a]])]
     :vector]))

(defn- range-rule
  "(range a b) on integers, one element at a time, once the facts say
  whether a < b: open, it stays, or it would unfold for ever."
  [ctx _ [a b :as args]]
  (cond
    (and (= 1 (count args)) (int-term? ctx a)) [:call 'range [:lit 0] a]
    (and (= 2 (count args)) (int-term? ctx a) (int-term? ctx b))
    (case (decide ctx (lt ctx a b))
      true [:sq [:econs a [:elems [:call 'range [:call 'inc a] b]]]]
      false [:sq t/enil]
      nil)
    :else nil))

(def ^:private call-rules
  "The computed rule for a call of each core fn that has one."
  {'+ sum-rule
   '- difference-rule
   'inc inc-dec-rule
   'dec inc-dec-rule
   '* product-rule
   '< comparison-rule
   '<= comparison-rule
   '> comparison-rule
   '>= comparison-rule
   'zero? sign-rule
   'pos? sign-rule
   'neg? sign-rule
   '= equality-rule
   'writ.prove.term/same same-rule
   'max extremum-rule
   'min extremum-rule
   'not not-rule
   'keep keep-rule
   'fn? fn?-rule
   'number? number?-rule
   'some? nil-test-rule
   'nil? nil-test-rule
   'list (fn [_ _ args] (t/seq-term args :seq))
   'vector (fn [_ _ args] (t/seq-term args :vector))
   'vec (fn [_ _ [a :as args]] (when (= 1 (count args)) [:sq [:elems a] :vector]))
   'apply apply-sum-rule
   'drop drop-rule
   'vector? kind-rule
   'map? kind-rule
   'set? kind-rule
   'concat concat-rule
   'identity (fn [_ _ [a :as args]] (when (= 1 (count args)) a))
   'first first-rule
   'bit-shift-left shift-rule
   'bit-shift-right shift-rule
   'quot division-rule
   'mod division-rule
   'rem division-rule
   'integer? integer?-rule
   'keyword? scalar-type-rule
   'string? scalar-type-rule
   'boolean? scalar-type-rule
   'char? scalar-type-rule
   'symbol? scalar-type-rule
   'reduce (fn [ctx _ [a b :as args]] (when (= 3 (count args)) (reduce-rule ctx a b (nth args 2))))
   'sort (fn [ctx _ [a :as args]] (when (= 1 (count args)) (sort-model ctx a)))
   'count count-rule
   'map-indexed (fn [_ _ [a b :as args]]
                  (when (= 2 (count args)) [:call 'map a [:call 'range [:lit 0] [:call 'count b]] b]))
   'mapv (fn [_ _ args] (when (<= 3 (count args) 4) [:sq [:elems (into [:call 'map] args)] :vector]))
   'nth nth-call-rule
   'subvec subvec-rule
   'range range-rule})

(defn- ap-rule
  "A fn value applied: a fn literal's body, a call, a lookup by a keyword,
  or the member of a set."
  [[_ f & args]]
  (cond
    (and (= :fn (head f)) (= (count (second f)) (count args)))
    (t/subst (nth f 2) (zipmap (second f) args))
    ;; a core fn value applied is a call of it, and a defn's an app
    (= :cfn (head f)) (into [:call (second f)] args)
    (= :dfn (head f)) (into [:app (second f)] args)
    ;; a keyword applied is a lookup, as (:k m) is
    (and (= :lit (head f)) (keyword? (second f)) (<= 1 (count args) 2))
    (into [:call 'get (first args) f] (rest args))
    ;; a set applied is the member equal to its argument, or nil
    (and (= :call (head f)) (= 'hash-set (second f)) (= 1 (count args)))
    (reduce (fn [else e] [:if [:call '= (first args) e] e else]) t/tnil (reverse (drop 2 f)))
    :else nil))

(defn- computed
  "The computed rules: a rewrite of t, or nil."
  [ctx x]
  (case (head x)
    :call
    (or
     (when-not (= 'hash-set (second x)) (ground-call x))
     (map-rule ctx (second x) (drop 2 x))
     (let [[_ f & args] x]
       (when-let [rule (get call-rules f)]
         (rule ctx f args))))
    :ap (ap-rule x)
    :le (let [d (decide ctx x)] (when (some? d) [:lit d]))
    :ieq (let [d (decide ctx x)] (when (some? d) [:lit d]))
    ;; the elements of a value that is always a seq, as a seq, are it
    :sq (let [e (second x)]
          (when (and (not= :vector (t/sq-kind x)) (= :elems (head e)) (seq-maker? ctx (second e)))
            (second e)))
    nil))

;; --- normalising ------------------------------------------------------------------

(defn- out-of-fuel! []
  (throw (ex-info "out of fuel" {::fuel true})))

(def ^:dynamic *last-terms*
  "When bound to an atom, keeps the terms rewritten as fuel runs low, for
  debugging a rewrite that does not terminate."
  nil)

(defn- burn!
  ([ctx] (burn! ctx nil))
  ([ctx x]
   (let [left (swap! (:fuel ctx) dec)]
     (some-> (:burned ctx) (swap! inc))
     (when (and *last-terms* x (< left 60)) (swap! *last-terms* conj x))
     (when (neg? left) (out-of-fuel!))
     ;; the law's allowance spent: rewriting runs out as it does out of fuel
     (when (work/spend! 1) (out-of-fuel!)))))

(declare normalize)

(defn- splittable? [c]
  (or (contains? #{:le :ieq} (head c))
      (and (= :call (head c)) (= 'not (second c)) (= :ieq (head (nth c 2))))))

(defn open-conditions
  "The conditions of the undecided ifs in t."
  [t]
  (keep (fn [x] (when (= :if (head x)) (nth x 1))) (t/subterms t)))

(declare assume)

(defn- shape-test?
  "Does condition c read the shape of a variable's value -- (seq xs),
  (first (rest t)), (nth v 0) -- which a case split or an induction
  could reveal?  An element at an index that is not a literal,
  (= k (nth xs i)), is no shape: no split on xs decides it."
  [c]
  (some (fn [x]
          (and (= :call (head x)) (some? (nth x 2 nil)) (seq (t/vars (nth x 2)))
               (or (contains? '#{seq first rest next empty? count second last
                                 sequential? vector? map? nil? some?}
                              (second x))
                   (and (= 'nth (second x)) (t/int-lit? (nth x 3 nil))))))
        (t/subterms c)))

(defn- settled?
  "Should a recursive definition, its arguments substituted in, be
  unfolded?  Its guards -- the tests of its if-tree, from the top -- are
  decided one by one, following the branch each takes.  It is unfolded
  when every guard left open is an integer comparison the prover can
  split on.  An open test on the shape of an unknown value (seq xs,
  first t) means it is too early: the call stays folded until induction
  or a split reveals that shape.  Once a guard has been decided, an open
  test of what a definition's call returns -- (and (bst? l) ...) after
  the tag is known -- is not a shape: the call stays folded until its
  own guards settle, and nor is a test no split could decide, such as
  an element at an index.  Only the guards are normalised, never the
  branches, so a recursive call inside a branch is not unfolded here."
  ([ctx body] (settled? ctx body false))
  ([ctx body decided?]
   (if (= :if (head body))
     (let [c (normalize ctx (nth body 1))
           tr (truthiness ctx c)]
       (cond
         (true? tr) (settled? ctx (nth body 2) true)
         (false? tr) (settled? ctx (nth body 3) true)
         (and (= :call (head c)) (= 'not (second c)))
         (settled? ctx [:if (nth c 2) (nth body 3) (nth body 2)] decided?)
         (splittable? c) (and (settled? (assume ctx c true) (nth body 2) decided?)
                              (settled? (assume ctx c false) (nth body 3) decided?))
         (and decided? (or (some #(= :app (head %)) (t/subterms c)) (not (shape-test? c))))
         (and (settled? ctx (nth body 2) true) (settled? ctx (nth body 3) true))
         :else false))
     true)))

(defn- moving-places
  "The places of recursive definition d, f's, that a call of itself in its
  body passes something other than the parameter there."
  [d f]
  (let [ps (vec (:params d))]
    (set (for [y (t/subterms (:body d))
               :when (and (= :app (head y)) (= f (second y)) (= (count ps) (count (drop 2 y))))
               [j a] (map-indexed vector (drop 2 y))
               :when (not= a (nth ps j))]
           j))))

(defn- unfold-recursive?
  "Should recursive definition d, f, be unfolded at a call on args, its
  body that call's?  When its guards are settled, or the call is on a
  constructor literal."
  [ctx d f args body]
  (or (and (settled? ctx body)
           ;; not on a part read off another value, (nth s 2): its
           ;; parts would be read in turn, a level per split,
           ;; without end -- a recursive definition opens on a
           ;; constructor, not on a destructor.  Only a place
           ;; the recursion moves counts: an argument passed on
           ;; as it is, the id of (index-of (rest ids) id) or
           ;; the message of (clause-of (next ps) msg), is never
           ;; taken apart a level per call
           (not-any? (fn [[j a]]
                       (and (contains? (moving-places d f) j)
                            (= :call (head a)) (contains? '#{nth first second rest next} (second a))
                            (not (contains? #{:sq :nil} (head (nth a 2 nil))))))
                     (map-indexed vector args)))
      ;; on a constructor literal its case is decided, and the
      ;; calls the branch makes are on the literal's fields:
      ;; (simplified? [:add a b]) opens to what it says of a and b.
      ;; Not beside a part of another value: (capture [:Cons ..]
      ;; (nth msgs i)) would open on the message's shape, a
      ;; split per level, where folded it is one condition
      (and (some #(and (= :sq (head %)) (= :econs (head (second %)))
                       (= :lit (head (nth (second %) 1))) (keyword? (second (nth (second %) 1))))
                 args)
           (every? #(or (symbol? %) (contains? #{:lit :nil :sq} (head %))) args))))

(defn- hold-own-calls!
  "Hold, in ctx, each call of f, normalised, in body -- and of each def
  that calls f back, which would otherwise open a level per split."
  [ctx f body]
  (swap! (:held ctx) into
         (for [y (t/subterms body)
               :when (and (= :app (head y))
                          (or (= f (second y))
                              (contains? (get-in ctx [:defs f :group]) (second y))))]
           (into [:app (second y)] (map #(normalize ctx %)) (drop 2 y)))))

(defn- vector-arg?
  "Is term a guaranteed to evaluate to a Clojure vector?"
  [ctx a]
  (or (= :vector (t/sq-kind a))
      (let [ty (term-type ctx a)] (and (seq? ty) (= 'Vec (first ty))))
      (true? (get (:facts ctx) [:call 'vector? a]))
      (and (= :call (head a)) (contains? '#{vector vec mapv filterv subvec} (second a)))
      (and (= :call (head a)) (contains? '#{conj assoc update} (second a))
           (<= 3 (count a)) (vector-arg? ctx (nth a 2)))
      (and (= :call (head a)) (= 'into (second a))
           (or (= 2 (count a)) (and (<= 3 (count a)) (vector-arg? ctx (nth a 2)))))
      (and (= :if (head a)) (vector-arg? ctx (nth a 2)) (vector-arg? ctx (nth a 3)))))

(defn- vector-params-ok?
  "Do arguments args satisfy every vector-specialized parameter of def d?"
  [ctx {:keys [params vector-params]} args]
  (or (empty? vector-params)
      (every? (fn [[p a]] (or (not (contains? vector-params p)) (vector-arg? ctx a)))
              (map vector params args))))

(defn- unfold
  "The body of definition call x, when it should be unfolded.  A recursive
  definition whose first guard is open is unfolded one level: each call
  of itself in the body is held, and a held call is unfolded only once
  the facts decide its own first guard -- or (f (inc i)) would unfold
  into (f (+ i 2)) and on until the fuel ran out.  A split on a guard
  decides it, and the next level opens then."
  [ctx x]
  (let [[_ f & args] x
        d (get-in ctx [:defs f])]
    (when (and d (= (count (:params d)) (count args))
               (vector-params-ok? ctx d args)
               (not (contains? @(:stuck ctx) x)))
      (let [body (t/subst (:body d) (zipmap (:params d) args))
            open? (delay (and (= :if (head body))
                              (nil? (truthiness ctx (normalize ctx (nth body 1))))))]
        (when-not (and (:recursive? d) (contains? @(:held ctx) x) @open?)
          (burn! ctx)
          (cond
            (not (:recursive? d)) (do (swap! (:unfolded ctx) conj f) body)
            (unfold-recursive? ctx d f args body)
            (do (swap! (:unfolded ctx) conj f)
                (when @open? (hold-own-calls! ctx f body))
                body)
            :else (do (swap! (:stuck ctx) conj x) nil)))))))

(defn hold-calls!
  "Hold, in ctx, each call of a recursive definition in t: normalised, it
  stays folded until the facts decide its first guard.  An induction
  hypothesis about (f (inc i)) rewrites only a goal where that call is
  folded, as it is under an unfolding of (f i)."
  [ctx t]
  (swap! (:held ctx) into
         (for [y (t/subterms t)
               :when (and (= :app (head y)) (:recursive? (get-in ctx [:defs (second y)])))]
           (into [:app (second y)] (map #(normalize ctx %)) (drop 2 y))))
  ctx)


(defn- recognizer-rule
  "A recognizer on a variable of its type is true.  A list recognizer on a
  concatenation is its parts'; on the elements of a value, the value's
  (nil being the empty list)."
  [ctx x]
  (when (and (= :app (head x)) (= 3 (count x)))
    (let [r (second x) u (nth x 2)
          ty (some (fn [[ty n]] (when (= n r) ty)) (get-in ctx [:recognizers :names]))]
      (cond
        (and ty (or (and (symbol? u) (= ty (get-in ctx [:types u])))
                    (and (= :sq (head u)) (symbol? (second u)) (seq? ty)
                         (contains? '#{List Vec} (first ty))
                         (= {:writ/elems (second ty)} (get-in ctx [:types (second u)])))))
        [:lit true]
        (and (contains? (get-in ctx [:recognizers :lists]) r) (= :sq (head u)))
        (let [e (second u)]
          (case (head e)
            :eapp [:if [:app r [:sq (nth e 1)]] [:app r [:sq (nth e 2)]] [:lit false]]
            :elems [:if [:call '= (second e) t/tnil] [:lit true] [:app r (second e)]]
            nil))
        :else nil))))

(defn- lift-if
  "A call, of a core fn or of a definition, with an if among its
  arguments, as an if of two calls: a call runs its arguments first, so
  the test runs either way.  Only the first such argument is lifted;
  normalising the branches lifts the rest."
  [x]
  (when (contains? #{:call :app} (head x))
    (let [args (vec (drop 2 x))
          i (first (keep-indexed (fn [i a] (when (= :if (head a)) i)) args))]
      (when i
        (let [[_ c a b] (nth args i)
              with (fn [v] (into [(head x) (second x)] (assoc args i v)))]
          [:if c (with a) (with b)])))))

(defn- strict
  "[:bottom] for a call, or a fn value applied, with an argument that
  throws: Clojure evaluates every argument before the call.  Not for a
  seq's elements, which a lazy seq may never compute."
  [x]
  (when (and (contains? #{:call :app :ap :le :ieq} (head x))
             (some #(= [:bottom] %) (if (= :ap (head x)) (rest x) (drop (if (contains? #{:le :ieq} (head x)) 1 2) x))))
    [:bottom]))

(defn- seq-only-param?
  "Does definition q read its i-th parameter only by its elements: each
  use (first p), (count p), (empty? p), (seq p) as an if's test, or p,
  (rest p) or (next p) passed to q itself at place i?  A vector and a seq
  of the same elements then give q the same answer, whichever it gets."
  [d q i]
  (let [p (nth (:params d) i)
        ok (fn ok [t]
             (cond
               (= t p) false
               (not (vector? t)) true
               (contains? #{:lit :cfn} (head t)) true
               (and (= :call (head t)) (contains? '#{first count empty?} (second t)) (= [p] (drop 2 t))) true
               (and (= :if (head t)) (= [:call 'seq p] (second t))) (every? ok (drop 2 t))
               (and (= :app (head t)) (= q (second t)) (< (+ 2 i) (count t))
                    (let [a (nth t (+ 2 i))]
                      (or (= a p) (and (= :call (head a)) (contains? '#{rest next} (second a)) (= [p] (drop 2 a))))))
               (every? ok (keep-indexed #(when (not= %1 (+ 2 i)) %2) t))
               (= :lin (head t)) (every? (fn [[a _]] (ok a)) (nth t 2))
               :else (every? ok (rest t))))]
    (boolean (and (:body d) (ok (:body d))))))

(defn- seq-args
  "Call x of a definition with each argument (vec y), y a seq or a vector
  never nil, read as y where the definition reads that parameter only by
  its elements (seq-only-param?): (index-of (mapv first cs) id) is
  (index-of (map first cs) id).  nil when none changes."
  [ctx x]
  (let [[_ q & args] x
        d (get-in ctx [:defs q])]
    (when (and d (= (count (:params d)) (count args)))
      (let [args2 (vec (map-indexed (fn [i a]
                                      (if-let [y (and (= :sq (head a)) (= :elems (head (second a)))
                                                      ;; an if here is a lazy seq's own test, which
                                                      ;; q may never run
                                                      (not= :if (head (second (second a))))
                                                      (seq-value? ctx (second (second a)))
                                                      (seq-only-param? d q i)
                                                      (second (second a)))]
                                        y a))
                                    args))]
        (when (not= args2 (vec args)) (into [:app q] args2))))))

(defn- step [ctx x]
  (or (strict x)
      (when (= :app (head x)) (seq-args ctx x))
      (ih-rewrite ctx x)
      (lemma-rewrite ctx x)
      (lift-if x)
      (when (and (contains? (:facts ctx) x) (not (contains? #{:le :ieq} (head x)))
                 (boolean-valued? ctx x) (boolean? (get (:facts ctx) x)))
        [:lit (get (:facts ctx) x)])
      (over-unread-if x)
      (apply-patterns (get @indexed (rule-key x)) x)
      (computed ctx x)
      (recognizer-rule ctx x)
      (when (= :app (head x)) (unfold ctx x))))

(defn- facts-vars
  "The variables of ctx's facts.  assume keeps them, with the facts they
  are of, as it adds each fact; a ctx whose facts came otherwise reads
  them afresh."
  [ctx]
  (let [[facts vs] (:facts-vars ctx)]
    (if (identical? facts (:facts ctx))
      @vs
      (into #{} (mapcat (comp t/vars key)) (:facts ctx)))))

(defn assume
  "ctx with condition c taken to be v.  A false 0 <= d is also kept as
  0 <= -d-1, the form the integer reasoning reads."
  [ctx c v]
  (if (and (= :call (head c)) (= 'not (second c)) (boolean? v))
    (assume ctx (nth c 2) (not v))
  (let [facts (assoc (:facts ctx) c v)
        facts (if (and (= :le (head c)) (false? v) (lin-of ctx (second c)))
                (assoc facts [:le (lin->term (lin+ (lin* -1 (lin-of ctx (second c))) {:c -1 :m {}}))] true)
                facts)]
    (assoc ctx :facts facts :memo (atom {}) :stuck (atom #{}) :int-memo (atom {})
           ;; the 0 <= -d-1 fact's variables are c's
           :facts-vars [facts (delay (into (facts-vars ctx) (t/vars c)))]))))

(defn- fn-height
  "How deep fn literals nest in t: 0 with none."
  [t]
  (if (vector? t)
    (+ (if (= :fn (head t)) 1 0) (reduce max 0 (map fn-height (rest t))))
    0))

(defn- canonical-params
  "A fn literal's parameters, named by their position and by how deep fn
  literals nest in its body, so two fns that differ only in the names of
  their parameters are one term, and a fact about one is a fact about the
  other.  An inner fn's parameters are never named like an outer one's:
  the outer's height is greater."
  [ps body]
  (let [h (inc (fn-height body))]
    (mapv #(symbol (str "%" h "_" %)) (range (count ps)))))

(defn- int-ish?
  "Is term t, not yet normalised, an integer: one int-term? knows, or
  inc, dec, +, - or * of such terms?"
  [ctx t]
  (or (int-term? ctx t)
      (and (= :call (head t)) (contains? '#{inc dec + - *} (second t))
           (seq (drop 2 t)) (every? #(int-ish? ctx %) (drop 2 t)))))

(declare prune-direct)

(defn- prune
  "A rewrite of call x that drops a part its value cannot depend on, made
  before x's arguments are normalised, so the part is never worked on: a
  lookup past an assoc or dissoc of another literal key, the value an
  assoc of the same key gives, and the count of a map, which is its
  collections' and not its fn's.  And an element or the count of a map
  or a range, read before the range is unrolled: under facts that bound
  an index, an unrolled range meets an nth that splits on the index,
  whose other case unrolls it again, a walk with no end.  Each holds
  where its left side returns, as every rule does."
  [ctx x]
  (when (= :call (head x))
    (or
     ;; what a binding throws matters only to a law that says nothing throws,
     ;; which symbolic evaluation proves: rewriting reads the body alone
     (when (= 'writ.prove.term/strict (second x)) (nth x 3))
     (prune-direct ctx x)
     ;; count or nth of a call of a definition that is not recursive: of its
     ;; body, not yet normalised, so a range in it is not unrolled first
     (let [[_ f m & more] x
           d (when (= :app (head m)) (get-in ctx [:defs (second m)]))]
       (when (and (contains? '#{count nth} f) d (not (:recursive? d)) (:params d)
                  (= (count (:params d)) (count (drop 2 m))))
         (when-let [y (prune ctx (into [:call f (t/subst (:body d) (zipmap (:params d) (drop 2 m)))] more))]
           (swap! (:unfolded ctx) conj (second m))
           (burn! ctx)
           y))))))

(defn- mapv->map
  "(mapv f xs ...) as (map f xs ...), which has the same elements."
  [m]
  (if (and (= :call (head m)) (= 'mapv (second m))) (into [:call 'map] (drop 2 m)) m))

(defn- unseq
  "The seq of a map or a range is the map or the range: neither is nil."
  [m]
  (let [e (when (= :sq (head m)) (second m))
        inner (when (= :elems (head e)) (second e))]
    (if (and (= :call (head inner)) (contains? '#{map mapv range} (second inner)))
      inner
      m)))

(defn- unvec
  "vec of a sequence is that sequence, element for element."
  [ctx m]
  (if (and (= :call (head m)) (= 'vec (second m)) (= 3 (count m))
           (sequential-term? ctx (nth m 2)))
    (nth m 2)
    m))

(defn- prune-nth
  "(nth m k2) of a map or a range, read without unrolling it."
  [ctx m k2 more]
  (when (and (nil? more) (= :call (head m)))
    (cond
      (and (= 'map (second m)) (<= 4 (count m) 6)
           (every? #(sequential-term? ctx (mapv->map %)) (drop 3 m)))
      (into [:ap (nth m 2)] (map (fn [c] [:call 'nth c k2]) (drop 3 m)))
      (and (= 'range (second m)) (<= 3 (count m) 4) (int-ish? ctx k2)
           (every? #(int-ish? ctx %) (drop 2 m)))
      (if (= 3 (count m)) k2 [:call '+ (nth m 2) k2])
      :else nil)))

(defn- peel
  "The map m read, its call or fn application opened up to a few levels
  without normalising: a lookup in an element of a pipeline reaches the
  assoc that builds it."
  [ctx m]
  (loop [m m, n 0]
    (let [y (cond
              (and (= :ap (head m)) (= :fn (head (second m)))
                   (= (count (second (second m))) (count (drop 2 m))))
              (t/subst (nth (second m) 2) (zipmap (second (second m)) (drop 2 m)))
              (= :call (head m)) (prune ctx m)
              :else nil)]
      (if (and y (< n 6)) (recur y (inc n)) m))))

(defn- prune-get
  "(get m k2 & more) on an exact key, past an assoc or dissoc of other
  literal keys."
  [ctx m k2 more]
  (when (and (<= 0 (count more) 1) (exact-key? k2))
    (let [peeled (peel ctx m)
          [_ g inner & kvs] (when (= :call (head peeled)) peeled)]
      (cond
        ;; an assoc of literal keys: the last value given k2, or past it
        (and (= 'assoc g) (seq kvs) (even? (count kvs))
             (every? exact-key? (take-nth 2 kvs)))
        (if-let [[_ v] (last (filter #(= k2 (first %)) (partition 2 kvs)))]
          v
          (into [:call 'get inner k2] more))
        (and (= 'dissoc g) (= 1 (count kvs)) (exact-key? (first kvs)) (not= (first kvs) k2))
        (into [:call 'get inner k2] more)
        (not= peeled m) (into [:call 'get peeled k2] more)
        :else nil))))

(defn- prune-count
  "(count m) of a map or a range, counted without unrolling it."
  [ctx m k2]
  (when (and (nil? k2) (= :call (head m)))
    (cond
      (and (= 'map (second m)) (<= 4 (count m) 6))
      (count-of-map ctx (drop 3 m))
      (and (= 'range (second m)) (= 3 (count m)) (int-ish? ctx (nth m 2)))
      [:call 'max (nth m 2) [:lit 0]]
      (and (= 'range (second m)) (= 4 (count m)) (int-ish? ctx (nth m 2)) (int-ish? ctx (nth m 3)))
      [:call 'max [:call '- (nth m 3) (nth m 2)] [:lit 0]]
      :else nil)))

(defn- prune-direct
  "prune's rules on x as it stands."
  [ctx x]
  (when (= :call (head x))
    (let [[_ f m k2 & more] x
          m (mapv->map (unseq (unvec ctx m)))]
      (case f
        nth (prune-nth ctx m k2 more)
        get (prune-get ctx m k2 more)
        count (prune-count ctx m k2)
        nil))))

(defn- normalize-if
  "An if normalised: its test decided, or its branches normalised under the
  test assumed true, and false."
  [ctx x]
  (let [c (normalize ctx (nth x 1))
        tr (truthiness ctx c)]
    (cond
      (= [:bottom] c) c
      (true? tr) (normalize ctx (nth x 2))
      (false? tr) (normalize ctx (nth x 3))
      (and (= :call (head c)) (= 'not (second c)))
      (normalize ctx [:if (nth c 2) (nth x 3) (nth x 2)])
      :else
      (let [a (normalize (assume ctx c true) (nth x 2))
            b (normalize (assume ctx c false) (nth x 3))]
        (cond (= a b) a
              ;; (if c true false) is c when c is a boolean
              (and (= [:lit true] a) (= [:lit false] b) (boolean-term? c)) c
              :else [:if c a b])))))

(defn- normalize-lin
  "A linear form with its atoms normalised, and folded back into one when
  they are still integers."
  [ctx x]
  (let [[_ c pairs] x
        atoms (map (fn [[a k]] [(normalize ctx a) k]) pairs)]
    (if (every? #(int-term? ctx (first %)) atoms)
      (lin->term (reduce lin+ {:c c :m {}}
                         (map (fn [[a k]] (lin* k (lin-of ctx a))) atoms)))
      [:lin c (vec atoms)])))

(defn- normalize-fn
  "A fn literal with canonical parameters and its body normalised."
  [ctx x]
  (let [[_ ps body] x
        ps* (canonical-params ps body)
        ;; a fact that names a parameter is about
        ;; some other value of that name: the body
        ;; must not read it as about its own
        bound (set ps*)
        ctx* (if (some bound (facts-vars ctx))
               (assoc ctx :facts (into {} (remove #(some bound (t/vars (key %)))) (:facts ctx))
                      :memo (atom {}) :stuck (atom #{}) :int-memo (atom {}))
               ctx)]
    [:fn ps* (normalize ctx* (t/subst body (zipmap ps ps*)))]))

(defn- normalize-parts
  "x with its parts normalised, before any rule is tried on the whole."
  [ctx x]
  (case (head x)
    :if (normalize-if ctx x)
    :lin (normalize-lin ctx x)
    :fn (normalize-fn ctx x)
    (if-let [y (prune ctx x)]
      (normalize ctx y)
      (into [(head x)] (map #(normalize ctx %)) (rest x)))))

(defn- rewrite-whole
  "x*, x with its parts normalised, rewritten as a whole and normalised
  again, or x* when nothing rewrites it."
  [ctx x x*]
  (if (= :if (head x))
    ;; a boolean law's left side is often an if: an induction
    ;; hypothesis or a lemma may still rewrite the whole of one
    (if-let [y (and (= :if (head x*))
                    (or (ih-rewrite ctx x*) (lemma-rewrite ctx x*)))]
      (do (burn! ctx) (normalize ctx y))
      x*)
    (do (burn! ctx x*)
        (if-let [y (step ctx x*)]
          (if (= y x*) x* (normalize ctx y))
          x*))))

(defn normalize
  "Rewrite t to normal form under ctx.  An if whose test is open gets its
  branches normalised under the test assumed true, and false."
  [ctx x]
  (if-let [hit (get @(:memo ctx) x)]
    hit
    (let [r (cond
              (symbol? x) x
              (not (vector? x)) x
              (contains? #{:lit :nil :enil :bottom :cfn} (head x)) x
              :else (rewrite-whole ctx x (normalize-parts ctx x)))]
      (when-not k/*provisional* (swap! (:memo ctx) assoc x r))
      r)))

(defn context
  "A fresh normalising context.  defs: name -> {:params :body :recursive?};
  types: variable -> type; tenv: data declarations."
  [{:keys [defs types tenv facts ih fuel lemmas lemmas-used recognizers burned unfolded asked trusted-rets trusted-used
           generalized? rets params return-cache]}]
  {:defs (or defs {}) :types (or types {}) :tenv (or tenv {})
   ;; a generalised goal's variable stands for a call at each place it is,
   ;; each an object of its own: no variable is taken to be one object
   :generalized? (boolean generalized?)
   :trusted-rets (or trusted-rets {}) :trusted-used trusted-used
   ;; the types the return check may take a fn's value to be of: those
   ;; proved, as its contract, or assumed, of arguments of its declared types
   :ret-types (let [proved (into #{} (map (comp str :name)) lemmas)]
                (into (or trusted-rets {})
                      (filter (fn [[f _]] (contains? proved (str (name f) "%contract"))))
                      rets))
   :sig-params (or params {})
   :return-cache (or return-cache (atom []))
   :recognizers (or recognizers {})
   :facts (or facts {}) :ih (or ih []) :lemmas (or lemmas [])
   :lemma-index (delay (index-rules (or lemmas [])))
   :lemmas-used (or lemmas-used (atom #{}))
   ;; the terms lemmas were tried on, when an atom
   :asked asked
   :memo (atom {}) :stuck (atom #{}) :unfolded (or unfolded (atom #{})) :used-ih (atom 0) :int-memo (atom {})
   :held (atom #{})
   ;; every rewrite of an attempt, across its contexts, for its telemetry
   :burned burned
   :fuel (atom (or fuel 20000))})

(defn without-lemmas
  "ctx with its facts and types alone: no hypotheses, no lemmas, and
  nothing kept that was worked out with them."
  [ctx]
  (assoc ctx :ih [] :lemmas [] :lemma-index (delay (index-rules []))
         :memo (atom {}) :int-memo (atom {}) :stuck (atom #{}) :held (atom #{}) :used-ih (atom 0)))

;; --- ground terms: the normaliser against the runtime ----------------------------

(def ^:private unary '[seq first rest next second empty? count not vec])

(def ^:private gen-key
  "A map's key: a keyword, or another literal, a string or an integer."
  (gen/elements [:a :b "a" "b" 1 2]))

(def ^:private gen-map
  "A map of literal keys, as a term: the shapes a spec's state takes, {\"c1\" 2}."
  (gen/fmap t/value->term (gen/map gen-key (gen/one-of [gen-int (gen/vector gen-int)]) {:max-elements 3})))

(def ^:private gen-keys
  "A set of keys, as a term: the keys a Closed record names."
  (gen/fmap t/value->term (gen/set gen-key {:max-elements 4})))

(defn- gen-record
  "A map as a record's value, as a term: a map of literal keys, a key
  assoc'd onto one or dissoc'd from one (another key than it names, now
  and then), nil, or a value of another kind."
  [sub]
  (let [m (gen/one-of [gen-map
                       (gen/fmap (fn [[m k v]] [:call 'assoc m (t/value->term k) v]) (gen/tuple gen-map gen-key sub))
                       (gen/fmap (fn [[m k]] [:call 'dissoc m (t/value->term k)]) (gen/tuple gen-map gen-key))])]
    (gen/one-of [m
                 (gen/fmap (fn [[m k v]] [:call 'assoc m (t/value->term k) v]) (gen/tuple m gen-key sub))
                 (gen/fmap (fn [[m k]] [:call 'dissoc m (t/value->term k)]) (gen/tuple m gen-key))
                 (gen/return t/tnil)
                 (gen/fmap t/value->term (gen/vector gen-int 0 2))])))

(defn- gen-ground [depth]
  (let [leaf (gen/fmap t/value->term gen-value)
        int-leaf (gen/fmap #(vector :lit %) gen-int)
        vec-leaf (gen/fmap t/value->term (gen/vector gen-int 0 3))
        index (gen/fmap #(vector :lit %) (gen/choose -1 3))]
    (if (zero? depth)
      (gen/one-of [leaf int-leaf])
      (let [sub (gen-ground (dec depth))]
        (gen/one-of
          [leaf
           (gen/fmap (fn [[f x]] [:call f x]) (gen/tuple (gen/elements unary) sub))
           (gen/fmap (fn [[f x y]] [:call f x y])
                     (gen/tuple (gen/elements '[cons concat list vector = writ.prove.term/same]) sub sub))
           (gen/fmap (fn [[f x y]] [:call f x y])
                     (gen/tuple (gen/elements '[+ - < <= = max]) int-leaf int-leaf))
           (gen/fmap (fn [[x i]] [:call 'nth x [:lit i] [:nil]]) (gen/tuple sub (gen/choose -1 3)))
           ;; nth with no default only on nil and plain lists: on jolt, nth
           ;; past the end of an empty lazy seq is nil while on () it throws,
           ;; and the model has one empty sequential, so it says [:bottom]
           (gen/fmap (fn [[x i]] [:call 'nth x [:lit i]])
                     (gen/tuple (gen/one-of [(gen/return t/tnil) leaf]) (gen/choose -1 3)))
           (gen/fmap (fn [[f g x]] [:call f g x])
                     (gen/tuple (gen/elements '[filter map]) (gen/elements sample-fns) sub))
           (gen/fmap (fn [[c a b]] [:if c a b]) (gen/tuple sub sub sub))
           (gen/fmap (fn [[f x]] [:call 'apply [:cfn f] x])
                     (gen/tuple (gen/elements '[<= < >= > +]) sub))
           (gen/fmap (fn [[f i x]] [:call 'reduce f i x])
                     (gen/tuple (gen/elements [[:cfn '+] [:cfn 'max]
                                               [:fn '[a b] [:call '+ 'a [:lit 1]]]
                                               [:fn '[a b] [:call 'cons 'b 'a]]])
                                int-leaf sub))
           (gen/fmap (fn [x] [:call 'integer? x]) sub)
           ;; conj onto a vector adds at its end; subvec of one, its elements
           ;; from i up to j, a vector; a lookup in a map of literal keys
           (gen/fmap (fn [[v x]] [:call 'conj v x]) (gen/tuple (gen/one-of [vec-leaf sub]) sub))
           (gen/fmap (fn [[v i]] [:call 'subvec v i]) (gen/tuple (gen/one-of [vec-leaf sub]) index))
           (gen/fmap (fn [[v i j]] [:call 'subvec v i j]) (gen/tuple (gen/one-of [vec-leaf sub]) index index))
           (gen/fmap (fn [[m k]] [:call 'get m (t/value->term k)]) (gen/tuple gen-map gen-key))
           (gen/fmap (fn [[m k v]] [:call 'get [:call 'assoc m (t/value->term k) v] (t/value->term k)])
                     (gen/tuple gen-map gen-key sub))
           ;; a Closed record's predicate, and what reads a whole map, of
           ;; maps that hold keys beyond those named
           (gen/fmap (fn [[m ks]] [:call 'writ.prove.term/closed? m ks]) (gen/tuple (gen-record sub) gen-keys))
           (gen/fmap (fn [[f m]] [:call f m]) (gen/tuple (gen/elements '[count keys vals empty? map?]) (gen-record sub)))
           (gen/fmap (fn [[f a b]] [:call f a b])
                     (gen/tuple (gen/elements '[= writ.prove.term/same]) (gen-record sub) (gen-record sub)))
           ;; the ops that read a sequential's kind, on values built from
           ;; literals: an unrealised seq that throws once realised is no
           ;; value the model has
           (gen/fmap (fn [[f x]] [:call f x])
                     (gen/tuple (gen/elements '[vector? map? set? str])
                                (gen/one-of [leaf
                                             (gen/fmap (fn [[f x y]] [:call f x y])
                                                       (gen/tuple (gen/elements '[list vector cons hash-set]) leaf leaf))
                                             (gen/fmap (fn [[f x]] [:call f x])
                                                       (gen/tuple (gen/elements '[vec seq rest first]) leaf))
                                             (gen/fmap (fn [[v x]] [:call 'conj v x]) (gen/tuple vec-leaf leaf))
                                             (gen/fmap (fn [[v i j]] [:call 'subvec v i j]) (gen/tuple vec-leaf index index))])))])))))

(defn ground-check
  "Normalise random closed terms and run both: wherever the original
  returns, the normal form returns an = value.  A term the normaliser
  runs out of fuel on has no normal form, so it claims nothing: a filter
  of ten undecided tests is 2^10 branches."
  ([] (ground-check 300 42))
  ([trials seed]
   (let [p (prop/for-all [x (gen-ground 3)]
             (let [o (returns #(t/evaluate x))
                   nf (when o
                        (try (normalize (context {}) x)
                             (catch clojure.lang.ExceptionInfo e
                               (if (::fuel (ex-data e)) ::no-normal-form (throw e)))))]
               (or (nil? o) (= ::no-normal-form nf)
                   (let [n (returns #(t/evaluate nf))]
                     (and n (t/same (second o) (second n)))))))
         res (tc/quick-check trials p :seed seed)]
     (if (:pass? res)
       {:ok true}
       {:ok false :counterexample (first (get-in res [:shrunk :smallest]))}))))

;; --- the models of clojure.core fns against the runtime -------------------------

(defn model-check
  "Run the sort model on random lists of integers -- lists, vectors and
  nil, with and without distinct -- against sort itself."
  ([] (model-check 300 42))
  ([trials seed]
   (let [ctx (context {:types '{xs (List Int)}})
         p (prop/for-all [xs (gen/one-of [(gen/return nil) (gen/list gen-int) (gen/vector gen-int)])
                          dedup? gen/boolean]
             (let [call (if dedup? [:call 'sort [:call 'distinct 'xs]] [:call 'sort 'xs])
                   want (realize (t/evaluate call {'xs xs}))]
               (and (= want (realize (t/evaluate (sort-model ctx (nth call 2)) {'xs xs})))
                    (= want (realize (t/evaluate (normalize ctx call) {'xs xs}))))))
         res (tc/quick-check trials p :seed seed)]
     (if (:pass? res)
       {:ok true}
       {:ok false :counterexample (get-in res [:shrunk :smallest])}))))
