(ns writ.prove-ends-fuzz-test
  "Seeded termination fuzzing for writ.prove.ends and writ.prove.returns.check.

  Generates deterministic random recursive definitions and groups across five
  categories -- direct integer recursion, direct collection recursion,
  mutually recursive 2- and 3-fn groups, loop/recur (including nested loops),
  and higher-order definitions/callbacks -- mixing terminating patterns,
  boundary cases, and deliberate non-terminating traps.

  Whenever writ.prove.ends/with-ends assigns :ends to a definition or
  writ.prove.returns.check/goal-returns? accepts a call site, the generated
  code is instrumented with a strict step counter and executed across
  concrete sample values drawn from the accepted types.  Any accepted call
  that loops, overflows the stack, or (for goal-returns?) throws fails the
  test."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.prove :as prover]
            [writ.prove.returns.check :as returns]
            [writ.prove.rewrite :as rw]
            [writ.prove.scheme :as sc]
            [writ.prove.translate :as tr]))

;; --- step-counted execution ---------------------------------------------------------

(def ^:private step-limit 5000)

(def ^:private steps (atom 0))

(defn tick!
  "Count one recursive call or loop iteration; throw when step-limit is passed."
  []
  (when (> (swap! steps inc) step-limit)
    (throw (ex-info "step budget exceeded" {::non-termination true}))))

(def ^:private sandbox-ns 'writ.prove-ends-fuzz-test.sandbox)

(defn- instrument
  "Insert (writ.prove-ends-fuzz-test/tick!) at the entry of every defn, loop,
  and fn body in form, preserving tail position for recur."
  [form]
  (cond
    (seq? form)
    (let [[h & more] form]
      (case h
        (ns declare quote) form
        defn (let [[nm params & body] more]
               (apply list 'defn nm params '(writ.prove-ends-fuzz-test/tick!) (map instrument body)))
        loop (let [[bindings & body] more
                   bs (vec (mapcat (fn [[b e]] [b (instrument e)]) (partition 2 bindings)))]
               (apply list 'loop bs '(writ.prove-ends-fuzz-test/tick!) (map instrument body)))
        let (let [[bindings & body] more
                  bs (vec (mapcat (fn [[b e]] [b (instrument e)]) (partition 2 bindings)))]
              (apply list 'let bs (map instrument body)))
        fn (if (symbol? (first more))
             (let [[nm params & body] more]
               (apply list 'fn nm params '(writ.prove-ends-fuzz-test/tick!) (map instrument body)))
             (let [[params & body] more]
               (apply list 'fn params '(writ.prove-ends-fuzz-test/tick!) (map instrument body))))
        case (let [[scrut & rest-forms] more
                   has-default? (odd? (count rest-forms))
                   pairs (partition 2 (if has-default? (butlast rest-forms) rest-forms))
                   clauses (mapcat (fn [[k v]] [k (instrument v)]) pairs)]
               (apply list 'case (instrument scrut)
                      (concat clauses (when has-default? [(instrument (last rest-forms))]))))
        (apply list (map instrument form))))
    (vector? form) (mapv instrument form)
    (map? form) (into (empty form) (map (fn [[k v]] [(instrument k) (instrument v)])) form)
    (set? form) (into (empty form) (map instrument) form)
    :else form))

(defn- eval-sandbox!
  "Evaluate instrumented forms inside sandbox-ns and return the namespace."
  [forms]
  (let [ns-obj (or (find-ns sandbox-ns) (create-ns sandbox-ns))]
    (doseq [sym (keys (ns-interns ns-obj))]
      (ns-unmap ns-obj sym))
    (binding [*ns* ns-obj]
      (refer 'clojure.core)
      (doseq [f (rest forms)]
        (eval (instrument f))))
    ns-obj))

(defn- run-call
  "Run f on args vs under step-limit, forcing the full printed value.
  Returns {:ok v}, {:loop kind}, or {:throws msg}."
  [f vs]
  (reset! steps 0)
  (try
    (let [v (apply f vs)]
      (pr-str v)
      {:ok v})
    (catch StackOverflowError _
      {:loop :stack-overflow})
    (catch Throwable e
      (if (::non-termination (ex-data e))
        {:loop :step-limit}
        {:throws (str (type e) ": " (ex-message e))}))))

;; --- samples & random helpers -------------------------------------------------------

(defn- pick [random xs]
  (nth (vec xs) (.nextInt random (count xs))))

(defn- chance? [random n of]
  (< (.nextInt random of) n))

(def ^:private type-samples
  {'Nat [0 1 2 3 5 10]
   'Int [-10 -3 -1 0 1 2 5 10]
   'Bool [true false]
   '(Vec Nat) [[] [0] [1] [1 2 3] [0 5 2]]
   '(Vec Int) [[] [-1] [-10 0] [1 2 3] [2 -3 1]]
   '(List Nat) ['() '(0) '(1) '(1 2 3)]
   '(List Int) ['() '(-1) '(-10 1) '(1 2 3)]
   '(Seq Nat) [[] [1 2] '() '(1 2 3)]
   '(Seq Int) [[] [-1 2] '() '(-3 0 1)]
   '(Maybe Nat) [nil 0 1 5]
   '(Maybe (Vec Nat)) [nil [] [1] [1 2 3]]
   '(Vec (Vec Nat)) [[] [[]] [[1] [2 3]]]
   'Any [nil 0 -1 -10 1 10 1.5 [] [1] [1 2 3] '() '(1 2) :a "ab" true false {} #{1}]})

(defn- sample-tuples
  "Concrete input tuples drawn from param-types (a seq of types), always
  covering key corner values plus deterministic random combinations."
  [random param-types extra-pool]
  (let [pools (mapv (fn [ty] (vec (or (get extra-pool ty)
                                      (get type-samples ty)
                                      (get type-samples 'Any))))
                    param-types)
        n (count pools)]
    (cond
      (zero? n) [[]]
      (= 1 n) (mapv vector (first pools))
      :else
      (let [;; Systematic corner pairs/triples: first few entries of each pool
            corners (let [small (mapv #(vec (take 3 %)) pools)]
                      (case n
                        2 (for [a (first small) b (second small)] [a b])
                        (for [a (take 2 (first small)) b (take 2 (second small)) c (take 2 (nth small 2))]
                          [a b c])))
            draws (repeatedly 10 (fn [] (mapv #(pick random %) pools)))]
        (vec (distinct (concat corners draws)))))))

;; --- category 1: direct integer recursion -------------------------------------------

(defn- int-guard [random sym]
  (pick random [(list 'pos? sym)
                (list 'neg? sym)
                (list 'zero? sym)
                (list '= sym 0)
                (list '= 0 sym)
                (list 'not (list 'zero? sym))
                (list 'not (list 'pos? sym))
                (list '< 0 sym)
                (list '<= 1 sym)
                (list '> sym 0)
                (list '>= sym 1)
                (list '> sym 1)
                (list '>= sym 2)
                (list '< sym 0)
                (list '< sym 10)
                (list '<= sym 10)
                (list 'and (list 'pos? sym) (list '> sym 1))
                (list 'or (list 'zero? sym) (list 'neg? sym))
                (list 'even? sym)]))

(defn- int-step [random sym]
  (pick random [(list 'dec sym)
                (list '- sym 1)
                (list '- sym 2)
                (list '- sym 3)
                (list 'inc sym)
                (list '+ sym 1)
                (list '+ sym 2)
                (list '- sym -1)
                (list '- sym 0)
                sym
                (list 'quot sym 2)
                (list 'quot sym 3)
                (list 'quot sym -2)
                (list 'quot sym 1)
                (list 'min (list 'dec sym) 5)
                (list 'max 0 (list 'dec sym))
                (list 'min sym 5)
                (list 'max sym 0)
                (list 'let ['m (list 'dec sym)] 'm)
                (list 'let ['m (list '- sym 2)] 'm)
                (list 'let ['m (list 'inc sym)] 'm)
                (list 'if (list 'even? sym) (list 'quot sym 2) (list 'dec sym))
                (list 'if (list 'even? sym) (list 'quot sym 2) (list 'inc (list '* 3 sym)))]))

(defn- gen-direct-int [random i]
  (let [kind (mod i 5)]
    (case kind
      ;; 1-arg int recursion with if/let/case
      (0 1)
      (let [g (int-guard random 'n)
            step (int-step random 'n)
            rec-call (case (.nextInt random 4)
                       0 (list 'f step)
                       1 (list '+ 1 (list 'f step))
                       2 (list 'let ['r (list 'f step)] (list 'inc 'r))
                       3 (if (chance? random 1 2)
                           (list '+ (list 'f (list 'dec 'n)) (list 'f (list '- 'n 2)))
                           (list 'f step)))
            body (cond
                   (chance? random 1 6)
                   (if (chance? random 1 2)
                     (list 'case 'n 0 0 1 1 rec-call)
                     (list 'case 'n 0 0 rec-call))
                   (chance? random 1 2)
                   (list 'if g rec-call 0)
                   :else
                   (list 'if g 0 rec-call))
            forms [(list 'ns sandbox-ns)
                   (list 'defn 'f '[n] body)]]
        {:category :direct-int
         :forms forms
         :calls [{:types {'n 'Nat} :form '(f n)}
                 {:types {'n 'Int} :form '(f n)}]})

      ;; 2-arg climbing / bound recursion
      2
      (let [cmp (pick random '[< <= > >=])
            bound (pick random '[b 10 (max b 0) (min b 10)])
            step-a (pick random '[(inc a) (+ a 1) (+ a 2) a (dec a)])
            step-b (pick random '[b b b (inc b) (dec b) 0])
            test (if (contains? '#{< <=} cmp) (list cmp 'a bound) (list cmp bound 'a))
            body (if (chance? random 1 4)
                   (list 'let ['d (list '- 'b 'a)] (list 'if (list 'pos? 'd) (list 'f step-a step-b) 0))
                   (list 'if test (list 'f step-a step-b) 0))
            forms [(list 'ns sandbox-ns)
                   (list 'defn 'f '[a b] body)]]
        {:category :direct-int
         :forms forms
         :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
                 {:types {'a 'Int 'b 'Int} :form '(f a b)}
                 {:types {'a 'Nat 'b 'Int} :form '(f a b)}]})

      ;; 2-arg lexicographic / mutual guard / Nat-violation trap
      3
      (let [ga (pick random '[(pos? a) (zero? a) (> a 0) (= a 0) (>= a 2)])
            gb (pick random '[(pos? b) (zero? b) (= b 0) (> b 0) (< b 5)])
            step-a1 (pick random '[(dec a) (- a 2) a b (inc a)])
            step-b1 (pick random '[b 0 -1 (dec b) (inc b) a])
            step-a2 (pick random '[a a (dec a) b (inc a)])
            step-b2 (pick random '[(dec b) (- b 2) (inc b) b])
            inner (if (contains? '#{zero? =} (first gb))
                    (list 'if gb 0 (list 'f step-a2 step-b2))
                    (list 'if gb (list 'f step-a2 step-b2) 0))
            body (if (contains? '#{zero? =} (first ga))
                   (list 'if ga inner (list 'f step-a1 step-b1))
                   (list 'if ga (list 'f step-a1 step-b1) inner))
            forms [(list 'ns sandbox-ns)
                   (list 'defn 'f '[a b] body)]]
        {:category :direct-int
         :forms forms
         :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
                 {:types {'a 'Int 'b 'Int} :form '(f a b)}]})

      ;; BigInt edge cases
      4
      (let [variant (mod (quot i 5) 5)
            [body extra]
            (case variant
              0 [(list 'if (list '> 'n 9223372036854775800) (list 'f (list 'dec 'n)) 0)
                 {'Nat [0 1 9223372036854775805 9223372036854775808N]
                  'Int [-1 0 9223372036854775805 9223372036854775808N]}]
              1 [(list 'if (list '< 'n 9223372036854775807) (list 'f (list 'inc 'n)) 0)
                 {'Nat [9223372036854775803 9223372036854775807 9223372036854775808N]
                  'Int [9223372036854775803 9223372036854775807 9223372036854775808N]}]
              2 [(list 'if (list 'pos? 'n) (list 'f (list 'quot 'n 2)) 0)
                 {'Nat [0 1 100000000000000000000N]
                  'Int [-100000000000000000000N -1 0 1 100000000000000000000N]}]
              3 [(list 'if (list 'neg? 'n) (list 'f (list 'quot 'n 2)) 0)
                 {'Nat [0 1 100000000000000000000N]
                  'Int [-100000000000000000000N -1 0 1 100000000000000000000N]}]
              4 [(list 'if (list '= 'n 100000000000000000000N) 0 (list 'f (list 'dec 'n)))
                 {'Nat [0 1 100000000000000000000N 100000000000000000005N]
                  'Int [-1 0 100000000000000000000N]}])
            forms [(list 'ns sandbox-ns)
                   (list 'defn 'f '[n] body)]]
        {:category :direct-int
         :forms forms
         :extra-samples extra
         :calls [{:types {'n 'Nat} :form '(f n)}
                 {:types {'n 'Int} :form '(f n)}]}))))

;; --- category 2: direct collection recursion ----------------------------------------

(defn- coll-guard [random sym]
  (pick random [(list 'empty? sym)
                (list 'seq sym)
                (list 'nil? sym)
                (list 'some? sym)
                (list 'not (list 'empty? sym))
                (list 'zero? (list 'count sym))
                (list 'pos? (list 'count sym))
                (list '<= 1 (list 'count sym))
                (list '<= 2 (list 'count sym))
                (list '< 0 (list 'count sym))
                (list 'empty? (list 'rest sym))
                (list 'next sym)]))

(defn- coll-step [random sym]
  (pick random [(list 'rest sym)
                (list 'next sym)
                (list 'butlast sym)
                (list 'drop 1 sym)
                (list 'drop 2 sym)
                (list 'drop 0 sym)
                (list 'drop -1 sym)
                (list 'subvec sym 1)
                (list 'subvec sym 1 (list 'count sym))
                (list 'subvec sym 0)
                (list 'pop sym)
                (list 'nthrest sym 1)
                (list 'nthnext sym 1)
                (list 'cons 1 sym)
                (list 'conj sym 1)
                sym
                (list 'let ['r (list 'rest sym)] 'r)
                (list 'let ['r (list 'next sym)] 'r)]))

(defn- gen-direct-coll [random i]
  (case (mod i 3)
    ;; 1-arg collection recursion
    0
    (let [g (coll-guard random 'v)
          step (coll-step random 'v)
          rec-expr (pick random [(list 'f step)
                                 (list 'inc (list 'f step))
                                 (list '+ (list 'first 'v) (list 'f step))])
          base-expr (pick random [0 (list 'count 'v)])
          stop-on-true? (contains? '#{empty? nil? zero?} (first g))
          body (if (if (chance? random 4 5) stop-on-true? (not stop-on-true?))
                 (list 'if g base-expr rec-expr)
                 (list 'if g rec-expr base-expr))
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f '[v] body)]
          ty (pick random '[(Vec Nat) (Vec Int) (List Nat) (Seq Nat) (Maybe (Vec Nat))])]
      {:category :direct-coll
       :forms forms
       :calls [{:types {'v ty} :form '(f v)}
               {:types {'v '(Vec Nat)} :form '(f v)}]})

    ;; 2-arg coll + climbing index / accumulator
    1
    (if (chance? random 1 2)
      (let [cmp (pick random '[< <=])
            step-v (pick random '[v v (rest v) (conj v 1)])
            step-i (pick random '[(inc i) (+ i 1) (+ i 2) i (dec i)])
            rec (pick random [(list 'f step-v step-i)
                              (list '+ (list 'nth 'v 'i) (list 'f step-v step-i))])
            body (list 'if (list cmp 'i (list 'count 'v)) rec 0)
            forms [(list 'ns sandbox-ns)
                   (list 'defn 'f '[v i] body)]]
        {:category :direct-coll
         :forms forms
         :calls [{:types {'v '(Vec Nat) 'i 'Nat} :form '(f v i)}
                 {:types {'v '(Vec Int) 'i 'Int} :form '(f v i)}]})
      (let [g (pick random '[(empty? v) (seq v) (nil? v)])
            step-v (pick random '[(rest v) (next v) (butlast v) (drop 1 v) (cons 1 v) v])
            step-acc (pick random '[(inc acc) (+ acc 1) acc])
            body (if (= 'seq (first g))
                   (list 'if g (list 'f step-v step-acc) 'acc)
                   (list 'if g 'acc (list 'f step-v step-acc)))
            forms [(list 'ns sandbox-ns)
                   (list 'defn 'f '[v acc] body)]]
        {:category :direct-coll
         :forms forms
         :calls [{:types {'v '(Vec Nat) 'acc 'Nat} :form '(f v acc)}
                 {:types {'v '(List Nat) 'acc 'Int} :form '(f v acc)}]}))

    ;; 2-arg coll + int lexicographic (including Nat-violation trap)
    2
    (let [gv (pick random '[(empty? v) (nil? v)])
          gn (pick random '[(pos? n) (zero? n) (= n 0)])
          step-v (pick random '[(rest v) (next v) (drop 1 v) v])
          next-n (pick random '[n 0 -1 (dec n) (inc n)])
          step-n (pick random '[(dec n) (- n 2) n (inc n)])
          inner (if (= 'pos? (first gn))
                  (list 'if gn (list 'f 'v step-n) 0)
                  (list 'if gn 0 (list 'f 'v step-n)))
          body (list 'if gv inner (list 'f step-v next-n))
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f '[v n] body)]]
      {:category :direct-coll
       :forms forms
       :calls [{:types {'v '(Vec Nat) 'n 'Nat} :form '(f v n)}
               {:types {'v '(Vec Int) 'n 'Int} :form '(f v n)}]})))

;; --- category 3: mutually recursive 2- and 3-fn groups ------------------------------

(defn- mutual-int-branch [random callee params]
  (let [p (first params)
        mode (pick random [:shrink-pos :shrink-zero :unchanged-pos :unchanged-bare :grow :sub2])
        other-args (when (= 2 (count params))
                     [(pick random [(second params) 0 -1 (list 'dec (second params))])])]
    (case mode
      :shrink-pos (list 'if (list 'pos? p) (apply list callee (list 'dec p) other-args) 0)
      :shrink-zero (list 'if (list 'zero? p) 0 (apply list callee (list 'dec p) other-args))
      :unchanged-pos (list 'if (list 'pos? p) (apply list callee p other-args) 0)
      :unchanged-bare (apply list callee p other-args)
      :grow (list 'if (list 'pos? p) (apply list callee (list 'inc p) other-args) 0)
      :sub2 (list 'if (list '>= p 2) (apply list callee (list '- p 2) other-args) 0))))

(defn- mutual-coll-branch [random callee]
  (let [mode (pick random [:rest-empty :next-nil :drop-empty :unchanged-empty :unchanged-bare :cons-trap :rest-nil-trap])]
    (case mode
      :rest-empty (list 'if (list 'empty? 'v) 0 (list callee (list 'rest 'v)))
      :next-nil (list 'if (list 'nil? 'v) 0 (list callee (list 'next 'v)))
      :drop-empty (list 'if (list 'empty? 'v) 0 (list callee (list 'drop 1 'v)))
      :unchanged-empty (list 'if (list 'empty? 'v) 0 (list callee 'v))
      :unchanged-bare (list callee 'v)
      :cons-trap (list 'if (list 'empty? 'v) 0 (list callee (list 'cons 1 'v)))
      :rest-nil-trap (list 'if (list 'nil? 'v) 0 (list callee (list 'rest 'v))))))

(defn- gen-mutual [random i]
  (case (mod i 4)
    ;; 2-fn int mutual recursion (1 or 2 args, including bare passthrough & self-call mix)
    0
    (let [two-arg? (chance? random 1 3)
          params (if two-arg? '[a b] '[n])
          f-body (cond
                   (and two-arg? (chance? random 1 2))
                   (list 'if '(pos? a)
                         (list 'g '(dec a) (pick random '[-1 0 b (dec b)]))
                         0)
                   (and (not two-arg?) (chance? random 1 4))
                   ;; self-call + mutual call mix
                   (list 'if (list 'pos? 'n)
                         (list 'if (list 'even? 'n) (list 'f (list 'dec 'n)) (list 'g (list 'dec 'n)))
                         0)
                   :else (mutual-int-branch random 'g params))
          g-body (if (and two-arg? (chance? random 1 2))
                   (list 'if (pick random '[(zero? b) (pos? b)])
                         (if (chance? random 1 2) 0 (list 'g 'a '(dec b)))
                         (list 'if '(pos? a) (list 'f '(dec a) 'b) (list 'g 'a '(dec b))))
                   (mutual-int-branch random 'f params))
          forms [(list 'ns sandbox-ns)
                 '(declare g)
                 (list 'defn 'f params f-body)
                 (list 'defn 'g params g-body)]
          calls (if two-arg?
                  [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
                   {:types {'a 'Int 'b 'Int} :form '(f a b)}]
                  [{:types {'n 'Nat} :form '(f n)}
                   {:types {'n 'Int} :form '(f n)}
                   {:types {'n 'Nat} :form '(g n)}
                   {:types {'n 'Int} :form '(g n)}])]
      {:category :mutual :forms forms :calls calls})

    ;; 2-fn collection mutual recursion
    1
    (let [f-body (mutual-coll-branch random 'g)
          g-body (mutual-coll-branch random 'f)
          forms [(list 'ns sandbox-ns)
                 '(declare g)
                 (list 'defn 'f '[v] f-body)
                 (list 'defn 'g '[v] g-body)]]
      {:category :mutual
       :forms forms
       :calls [{:types {'v '(Vec Nat)} :form '(f v)}
               {:types {'v '(List Nat)} :form '(f v)}
               {:types {'v '(Vec Int)} :form '(g v)}]})

    ;; 3-fn mutual recursion (int or coll, including sub-cycle traps)
    2
    (if (chance? random 2 3)
      (let [sub-cycle-trap? (chance? random 1 4)
            f-body (mutual-int-branch random 'g '[n])
            g-body (mutual-int-branch random 'h '[n])
            h-body (if sub-cycle-trap?
                     (list 'if (list 'pos? 'n) (list 'if (list 'even? 'n) (list 'g 'n) (list 'f (list 'dec 'n))) 0)
                     (mutual-int-branch random 'f '[n]))
            forms [(list 'ns sandbox-ns)
                   '(declare g h)
                   (list 'defn 'f '[n] f-body)
                   (list 'defn 'g '[n] g-body)
                   (list 'defn 'h '[n] h-body)]]
        {:category :mutual
         :forms forms
         :calls [{:types {'n 'Nat} :form '(f n)}
                 {:types {'n 'Int} :form '(f n)}
                 {:types {'n 'Nat} :form '(h n)}]})
      (let [f-body (mutual-coll-branch random 'g)
            g-body (mutual-coll-branch random 'h)
            h-body (mutual-coll-branch random 'f)
            forms [(list 'ns sandbox-ns)
                   '(declare g h)
                   (list 'defn 'f '[v] f-body)
                   (list 'defn 'g '[v] g-body)
                   (list 'defn 'h '[v] h-body)]]
        {:category :mutual
         :forms forms
         :calls [{:types {'v '(Vec Nat)} :form '(f v)}
                 {:types {'v '(List Nat)} :form '(g v)}]}))

    ;; 2-arg permuted mutual recursion (different param slots shrink across group)
    3
    (let [shrink-f? (chance? random 3 4)
          trap-g? (chance? random 1 4)
          f-body (if shrink-f?
                   (list 'if (list 'pos? 'a) (list 'g 'b (list 'dec 'a)) 0)
                   (list 'if (list 'pos? 'a) (list 'g 'b 'a) 0))
          g-body (if trap-g?
                   (list 'if (list 'pos? 'y) (list 'f (list 'inc 'y) 'x) 0)
                   (list 'if (list 'pos? 'y) (list 'f 'y 'x) 0))
          forms [(list 'ns sandbox-ns)
                 '(declare g)
                 (list 'defn 'f '[a b] f-body)
                 (list 'defn 'g '[x y] g-body)]]
      {:category :mutual
       :forms forms
       :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
               {:types {'a 'Int 'b 'Int} :form '(f a b)}]})))

;; --- category 4: loop/recur ---------------------------------------------------------

(defn- gen-loop [random i]
  (case (mod i 5)
    ;; Single int loop (countdown, climbing, quot, non-descending traps)
    0
    (let [pattern (pick random [:down :climb :climb-2 :quot :zero-down :spin-up :spin-same :moving-goalpost])
          [params body calls]
          (case pattern
            :down ['[n]
                   '(loop [i n acc 0] (if (pos? i) (recur (dec i) (inc acc)) acc))
                   [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
            :climb ['[n]
                    '(loop [i 0 acc 0] (if (< i n) (recur (inc i) (+ acc i)) acc))
                    [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
            :climb-2 ['[n]
                      '(loop [i 0] (if (< i n) (recur (+ i 2)) i))
                      [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
            :quot ['[n]
                   '(loop [i n acc 0] (if (pos? i) (recur (quot i 2) (inc acc)) acc))
                   [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
            :zero-down ['[n]
                        '(loop [i n] (if (zero? i) 0 (recur (dec i))))
                        [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
            :spin-up ['[n]
                      '(loop [i n] (if (pos? i) (recur (inc i)) 0))
                      [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
            :spin-same ['[n]
                        '(loop [i 0] (if (< i n) (recur i) 0))
                        [{:types {'n 'Nat} :form '(f n)}]]
            :moving-goalpost ['[n]
                              '(loop [i 0 lim n] (if (< i lim) (recur (inc i) (inc lim)) i))
                              [{:types {'n 'Nat} :form '(f n)}]])
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f params body)]]
      {:category :loop :forms forms :calls calls})

    ;; Collection loop (rest/next/drop/index climbing + traps)
    1
    (let [g (pick random '[(empty? xs) (seq xs) (nil? xs)])
          step (pick random '[(rest xs) (next xs) (butlast xs) (drop 1 xs) (cons 1 xs) xs])
          body (if (chance? random 1 3)
                 (let [cmp (pick random '[< <=])
                       si (pick random '[(inc i) i (dec i)])]
                   (list 'loop '[i 0 acc 0]
                         (list 'if (list cmp 'i (list 'count 'v))
                               (list 'recur si (list '+ 'acc (list 'nth 'v 'i)))
                               'acc)))
                 (if (= 'seq (first g))
                   (list 'loop '[xs v k 0] (list 'if g (list 'recur step '(inc k)) 'k))
                   (list 'loop '[xs v k 0] (list 'if g 'k (list 'recur step '(inc k))))))
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f '[v] body)]]
      {:category :loop
       :forms forms
       :calls [{:types {'v '(Vec Nat)} :form '(f v)}
               {:types {'v '(List Nat)} :form '(f v)}]})

    ;; Swapped / reordered args & Nat-violation multi-binding loops
    2
    (let [variant (mod (quot i 5) 5)
          [params body calls]
          (case variant
            ;; Swapped args trap: (recur b a)
            0 ['[x y]
               '(loop [a x b y] (if (pos? a) (recur b a) 0))
               [{:types {'x 'Nat 'y 'Nat} :form '(f x y)}]]
            ;; Second arg shrinks, first unchanged (terminates)
            1 ['[x y]
               '(loop [a x b y] (if (pos? b) (recur a (dec b)) a))
               [{:types {'x 'Nat 'y 'Nat} :form '(f x y)} {:types {'x 'Int 'y 'Int} :form '(f x y)}]]
            ;; First arg modified before shrinking second arg
            2 ['[x y]
               '(loop [a x b y] (if (pos? b) (recur (inc a) (dec b)) a))
               [{:types {'x 'Nat 'y 'Nat} :form '(f x y)}]]
            ;; Nat-violation loop trap: branch 1 sets i to -1, branch 2 relies on i being Nat
            3 ['[n]
               '(loop [j n i 0]
                  (if (pos? j)
                    (recur (dec j) -1)
                    (if (zero? i) 0 (recur j (dec i)))))
               [{:types {'n 'Nat} :form '(f n)}]]
            ;; Lexicographic 2-binding loop (terminates!)
            4 ['[x y]
               '(loop [a x b y]
                  (if (pos? a)
                    (recur (dec a) b)
                    (if (pos? b) (recur a (dec b)) 0)))
               [{:types {'x 'Nat 'y 'Nat} :form '(f x y)} {:types {'x 'Int 'y 'Int} :form '(f x y)}]])
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f params body)]]
      {:category :loop :forms forms :calls calls})

    ;; Nested loops (outer + inner, mixing terminating & traps)
    3
    (let [outer-ok? (chance? random 3 4)
          inner-ok? (chance? random 3 4)
          inner-mode (pick random [:down-m :climb-to-i :down-i :nested-nat-trap])
          body (if (= :nested-nat-trap inner-mode)
                 '(loop [a n b 0]
                    (if (pos? a)
                      (recur (dec a) -1)
                      (loop [c b]
                        (if (zero? c) 0 (recur (dec c))))))
                 (let [inner-loop (case inner-mode
                                    :down-m (if inner-ok?
                                              '(loop [j m s acc] (if (pos? j) (recur (dec j) (inc s)) s))
                                              '(loop [j m s acc] (if (pos? j) (recur (inc j) (inc s)) s)))
                                    :climb-to-i (if inner-ok?
                                                  '(loop [j 0 s acc] (if (< j i) (recur (inc j) (inc s)) s))
                                                  '(loop [j 0 s acc] (if (< j i) (recur j (inc s)) s)))
                                    :down-i (if inner-ok?
                                              '(loop [j i s acc] (if (pos? j) (recur (dec j) (inc s)) s))
                                              '(loop [j i s acc] (if (zero? j) s (recur (dec j) (inc s))))))
                       outer-step (if outer-ok? '(dec i) '(inc i))]
                   (list 'loop '[i n acc 0]
                         (list 'if '(pos? i)
                               (list 'recur outer-step inner-loop)
                               'acc))))
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f '[n m] body)]]
      {:category :loop
       :forms forms
       :calls [{:types {'n 'Nat 'm 'Nat} :form '(f n m)}
               {:types {'n 'Int 'm 'Int} :form '(f n m)}]})

    ;; defn-level tail recur (no loop form)
    4
    (let [ga (pick random '[(pos? a) (zero? a) (< a b)])
          step-a (pick random '[(dec a) (- a 2) (inc a) (+ a 2) a])
          step-b (pick random '[b (inc b) (dec b)])
          body (if (= 'zero? (first ga))
                 (list 'if ga 0 (list 'recur step-a step-b))
                 (list 'if ga (list 'recur step-a step-b) 0))
          forms [(list 'ns sandbox-ns)
                 (list 'defn 'f '[a b] body)]]
      {:category :loop
       :forms forms
       :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
               {:types {'a 'Int 'b 'Int} :form '(f a b)}]})))

;; --- category 5: higher-order definitions & callbacks -------------------------------

(def ^:private ho-base-fns
  '[(defn down [n] (if (pos? n) (down (dec n)) 0))
    (defn spins [n] (if (zero? n) 0 (spins (dec n))))
    (defn spin [n] (if (pos? n) (spin (inc n)) 0))
    (defn over [cb n] (if (pos? n) (cb (dec n)) 0))
    (defn over0 [cb n] (if (zero? n) 0 (cb (dec n))))
    (defn call-cb [cb x] (cb x))
    (defn each [cb v] (if (empty? v) 0 (if (cb (first v)) (each cb (rest v)) 0)))
    (defn apply-n [cb n x] (if (pos? n) (apply-n cb (dec n) (cb x)) x))
    (defn fold-v [cb acc v] (if (empty? v) acc (fold-v cb (cb acc (first v)) (rest v))))
    (defn self-app [cb n] (if (pos? n) (cb cb n) 0))])

(defn- gen-higher-order [random i]
  (case (mod i 5)
    ;; Passing closed callbacks (core, terminating, Nat-only, looping, comp, fn literals) to HOFs
    0
    (let [cb (pick random '[inc pos? down spins spin
                            (fn [x] (inc (down x)))
                            (fn [x] (spins (dec x)))
                            (fn [x] (spin (inc x)))
                            (comp inc down)
                            (comp inc spins)
                            (comp inc spin)])
          call-kind (pick random [:over :over0 :each :apply-n :call-cb :map-reduce])
          forms (into [(list 'ns sandbox-ns)] ho-base-fns)
          calls (case call-kind
                  :over [{:types {'n 'Nat} :form (list 'over cb 'n)}
                         {:types {'n 'Int} :form (list 'over cb 'n)}]
                  :over0 [{:types {'n 'Nat} :form (list 'over0 cb 'n)}
                          {:types {'n 'Int} :form (list 'over0 cb 'n)}]
                  :each [{:types {'v '(Vec Nat)} :form (list 'each cb 'v)}
                         {:types {'v '(Vec Int)} :form (list 'each cb 'v)}]
                  :apply-n [{:types {'n 'Nat 'x 'Nat} :form (list 'apply-n cb 'n 'x)}
                            {:types {'n 'Nat 'x 'Int} :form (list 'apply-n cb 'n 'x)}]
                  :call-cb [{:types {'n 'Nat} :form (list 'call-cb cb 'n)}
                            {:types {'n 'Int} :form (list 'call-cb cb 'n)}]
                  :map-reduce [{:types {'v '(Vec Nat)} :form (list 'reduce '+ 0 (list 'map cb 'v))}
                               {:types {'v '(Vec Int)} :form (list 'reduce '+ 0 (list 'map cb 'v))}])]
      {:category :higher-order :forms forms :calls calls})

    ;; Capturing callbacks passed to HOFs or core HOFs
    1
    (let [inner (pick random '[(+ k (down x)) (+ k (spins x)) (+ k (spin x)) (+ k x) (spins (- x k))])
          cb (list 'fn '[x] inner)
          ho (pick random [:each :over :mapv :fold])
          forms (into [(list 'ns sandbox-ns)] ho-base-fns)
          calls (case ho
                  :each [{:types {'k 'Nat 'v '(Vec Nat)} :form (list 'each cb 'v)}
                         {:types {'k 'Int 'v '(Vec Int)} :form (list 'each cb 'v)}]
                  :over [{:types {'k 'Nat 'n 'Nat} :form (list 'over cb 'n)}
                         {:types {'k 'Int 'n 'Int} :form (list 'over cb 'n)}]
                  :mapv [{:types {'k 'Nat 'v '(Vec Nat)} :form (list 'mapv cb 'v)}
                         {:types {'k 'Int 'v '(Vec Int)} :form (list 'mapv cb 'v)}]
                  :fold [{:types {'k 'Nat 'v '(Vec Nat)}
                          :form (list 'fold-v (list 'fn '[a x] (list '+ 'a inner)) 0 'v)}])]
      {:category :higher-order :forms forms :calls calls})

    ;; Returning fns and passing returned / let-bound fns
    2
    (let [ret-body (pick random '[(+ k (down x)) (+ k (spins x)) (+ k (spin x)) (+ k x)])
          forms (into [(list 'ns sandbox-ns)]
                      (concat ho-base-fns
                              [(list 'defn 'mk '[k] (list 'fn '[x] ret-body))
                               (list 'defn 'use-mk '[k v] (list 'let ['cb (list 'fn '[x] ret-body)]
                                                                (list 'each 'cb 'v)))
                               (list 'defn 'use-mk-n '[k n] (list 'over (list 'mk 'k) 'n))]))]
      {:category :higher-order
       :forms forms
       :calls [{:types {'k 'Nat 'v '(Vec Nat)} :form '(use-mk k v)}
               {:types {'k 'Int 'v '(Vec Int)} :form '(use-mk k v)}
               {:types {'k 'Nat 'n 'Nat} :form '(use-mk-n k n)}]})

    ;; Callback-recursion traps (self-app, over-self, maps-self, mutual callback recursion)
    3
    (let [variant (mod (quot i 5) 5)
          [extra-defs calls]
          (case variant
            0 [[]
               [{:types {'n 'Nat} :form '(self-app self-app n)}
                {:types {'n 'Int} :form '(self-app self-app n)}]]
            1 [['(defn over-self [n] (if (pos? n) (over (fn [m] (over-self (inc m))) n) 0))]
               [{:types {'n 'Nat} :form '(over-self n)}]]
            2 [['(defn call-self [n] (if (pos? n) (call-cb (fn [m] (call-self m)) n) 0))]
               [{:types {'n 'Nat} :form '(call-self n)}]]
            3 [['(defn maps-self [n] (if (pos? n) (count (map maps-self (list n))) 0))]
               [{:types {'n 'Nat} :form '(maps-self n)}]]
            4 [['(defn sa [p q n] (if (pos? n) (p q p n) 0))
                '(defn sb [p q n] (if (pos? n) (p q p n) 0))]
               [{:types {'n 'Nat} :form '(sa sb sa n)}]])
          forms (into [(list 'ns sandbox-ns)] (concat ho-base-fns extra-defs))]
      {:category :higher-order :forms forms :calls calls})

    ;; Higher-order fn that recurses on a collection/int while invoking its callback
    4
    (let [guard (pick random '[(empty? v) (seq v) (nil? v)])
          step (pick random '[(rest v) (next v) (drop 1 v) v (cons 1 v)])
          ho-body (if (= 'seq (first guard))
                    (list 'if guard (list '+ (list 'cb (list 'first 'v)) (list 'f 'cb step)) 0)
                    (list 'if guard 0 (list '+ (list 'cb (list 'first 'v)) (list 'f 'cb step))))
          cb (pick random '[inc down spins spin (fn [x] (inc x))])
          forms (into [(list 'ns sandbox-ns)]
                      (concat ho-base-fns [(list 'defn 'f '[cb v] ho-body)]))]
      {:category :higher-order
       :forms forms
       :calls [{:types {'v '(Vec Nat)} :form (list 'f cb 'v)}
               {:types {'v '(Vec Int)} :form (list 'f cb 'v)}]})))

;; --- checker + execution driver -----------------------------------------------------

(defn- qualify
  "Qualify every symbol in form that names a defn in forms."
  [forms form]
  (let [names (into {} (keep #(when (and (seq? %) (= 'defn (first %)))
                                [(second %) (symbol (str sandbox-ns) (str (second %)))])
                             forms))]
    (walk/postwalk #(if (and (symbol? %) (nil? (namespace %)) (contains? names %))
                      (get names %)
                      %)
                   form)))

(defn- term-of
  "Translate form to a prover term over vars, or nil if outside the prover."
  [own forms vars form]
  (try
    (let [goal (first (:goals (sc/goal (tr/context own) (vec vars) (list '= :it (qualify forms form)))))]
      (when (some #{[:lit :it]} goal)
        (first (remove #{[:lit :it]} (drop 2 goal)))))
    (catch clojure.lang.ExceptionInfo _ nil)))

(defn- check-ends-def
  "Verify a top-level defn q that with-ends marked as ending at (:ends d):
  running it on concrete finite inputs of (:ends d) must not loop."
  [random ns-obj q d extra-samples forms]
  (let [ends (:ends d)
        nm (symbol (name q))
        v (ns-resolve ns-obj nm)]
    (when (and ends v (bound? v))
      (let [f @v
            tuples (sample-tuples random ends extra-samples)]
        (some (fn [vs]
                (let [res (run-call f vs)]
                  (when (:loop res)
                    {:where :with-ends :fn q :ends ends :args vs :result res :forms forms})))
              tuples)))))

(defn- check-returns-call
  "Check goal-returns? on a call site; if accepted, execute it on concrete
  inputs of its parameter types and fail on non-termination OR any throw."
  [random known ns-delay {:keys [types form]} extra-samples forms]
  (let [vars (vec (keys types))
        term (term-of (:own known) forms vars form)]
    (when (and term
               (returns/goal-returns? (rw/context (assoc known :types types :fuel 20000)) #{} term))
      (let [ns-obj @ns-delay
            compiled (when ns-obj
                       (binding [*ns* ns-obj]
                         (try (eval (list 'fn vars (instrument form)))
                              (catch Throwable _ nil))))
            tuples (sample-tuples random (mapv types vars) extra-samples)
            failure (when compiled
                      (some (fn [vs]
                              (let [res (run-call compiled vs)]
                                (when (or (:loop res) (:throws res))
                                  {:where :goal-returns? :form form :types types :args vs
                                   :result res :forms forms})))
                            tuples))]
        {:accepted? true :failure failure}))))

(defn- run-case
  "Check one generated case against with-ends and goal-returns?.
  Returns {:accepted-ends n :accepted-returns n :failures [...]}"
  [random {:keys [forms sigs calls extra-samples]}]
  (let [[defs own] (prover/definitions [[sandbox-ns forms]] (or sigs {}))
        known {:defs defs :own own :tenv {} :target sandbox-ns :allow-vacuous true
               :return-cache (atom [])}
        top-names (set (keep #(when (and (seq? %) (= 'defn (first %)))
                                (symbol (str sandbox-ns) (str (second %))))
                             forms))
        ends-defs (filter (fn [[q d]] (and (contains? top-names q) (:ends d))) defs)
        ;; Evaluate sandbox lazily only when at least one check accepts
        ns-delay (delay (try (eval-sandbox! forms) (catch Throwable _ nil)))
        ends-failures (vec (keep (fn [[q d]]
                                   (when-let [ns-obj @ns-delay]
                                     (check-ends-def random ns-obj q d extra-samples forms)))
                                 ends-defs))
        call-results (mapv #(check-returns-call random known ns-delay % extra-samples forms) calls)
        ret-accepted (count (filter :accepted? call-results))
        ret-failures (vec (keep :failure call-results))]
    {:accepted-ends (count ends-defs)
     :accepted-returns ret-accepted
     :failures (into ends-failures ret-failures)}))

(defn- fuzz-category
  "Run n seeded cases of a category generator.
  Returns {:failures [...] :accepted-ends n :accepted-returns n}."
  [seed n gen-fn]
  (let [random (java.util.Random. seed)]
    (reduce (fn [acc i]
              (let [case-map (gen-fn random i)
                    {:keys [accepted-ends accepted-returns failures]} (run-case random case-map)]
                (-> acc
                    (update :accepted-ends + accepted-ends)
                    (update :accepted-returns + accepted-returns)
                    (update :failures into (map #(assoc % :seed seed :index i) failures)))))
            {:failures [] :accepted-ends 0 :accepted-returns 0}
            (range n))))

;; --- tests --------------------------------------------------------------------------

(deftest direct-int-termination-fuzz
  (let [{:keys [failures accepted-ends accepted-returns]} (fuzz-category 31301 150 gen-direct-int)]
    (is (= [] (vec (take 5 failures))))
    (testing "non-vacuous acceptance coverage"
      (is (<= 20 accepted-ends))
      (is (<= 20 accepted-returns)))))

(deftest direct-coll-termination-fuzz
  (let [{:keys [failures accepted-ends accepted-returns]} (fuzz-category 31302 140 gen-direct-coll)]
    (is (= [] (vec (take 5 failures))))
    (testing "non-vacuous acceptance coverage"
      (is (<= 15 accepted-ends))
      (is (<= 15 accepted-returns)))))

(deftest mutual-recursion-termination-fuzz
  (let [{:keys [failures accepted-ends accepted-returns]} (fuzz-category 31303 150 gen-mutual)]
    (is (= [] (vec (take 5 failures))))
    (testing "non-vacuous acceptance coverage"
      (is (<= 15 accepted-ends))
      (is (<= 15 accepted-returns)))))

(deftest loop-recur-termination-fuzz
  (let [{:keys [failures accepted-returns]} (fuzz-category 31304 75 gen-loop)]
    (is (= [] (vec (take 5 failures))))
    (testing "non-vacuous acceptance coverage"
      (is (<= 15 accepted-returns)))))

(deftest higher-order-termination-fuzz
  (let [{:keys [failures accepted-returns]} (fuzz-category 31305 100 gen-higher-order)]
    (is (= [] (vec (take 5 failures))))
    (testing "non-vacuous acceptance coverage"
      (is (<= 20 accepted-returns)))))
