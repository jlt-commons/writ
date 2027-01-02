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
  concrete sample values drawn from the accepted types.  Any sandbox
  evaluation or compilation failure, or any accepted call that loops,
  overflows the stack, or (for goal-returns?) throws fails the test."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.book :as book]
            [writ.check :as ck]
            [writ.prove :as prover]
            [writ.prove.returns.check :as returns]
            [writ.prove.rewrite :as rw]
            [writ.prove.scheme :as sc]
            [writ.prove.term :as t]
            [writ.prove.translate :as tr]))

(def ^:private external-ns 'writ.prove-ends-fuzz-test.external)

;; --- step-counted execution ---------------------------------------------------------

(def ^:private step-limit 5000)

(def ^:private steps (atom 0))

(def ^:private executed-loops (atom #{}))

(defn record-loop!
  "Record that loop `idx` inside defn `owner` executed at runtime."
  [owner idx]
  (swap! executed-loops conj [owner idx]))

(defn tick!
  "Count one recursive call or loop iteration; throw when step-limit is passed."
  []
  (when (> (swap! steps inc) step-limit)
    (throw (ex-info "step budget exceeded" {::non-termination true}))))

(def ^:private sandbox-ns 'writ.prove-ends-fuzz-test.sandbox)

(defn- instrument-bindings [bindings inst]
  (vec (mapcat (fn [[b e]] [b (inst e)]) (partition 2 bindings))))

(defn- instrument
  "Insert (writ.prove-ends-fuzz-test/tick!) at the entry of every defn, loop,
  and fn body in form, preserving tail position for recur. Inside a defn,
  also record each individual loop entry by its post-inits/pre-body index."
  ([form] (instrument form nil))
  ([form ctx]
   (let [inst #(instrument % ctx)]
     (cond
       (seq? form)
       (let [[h & more] form]
         (case h
           (ns declare quote) form
           defn (let [[nm params & body] more
                      owner (symbol (str sandbox-ns) (str nm))
                      ctx' {:owner owner :loop-idx (atom -1)}
                      body' (mapv #(instrument % ctx') body)]
                  (apply list 'defn nm params '(writ.prove-ends-fuzz-test/tick!) body'))
           loop (let [[bindings & body] more
                      bindings' (instrument-bindings bindings inst)
                      mark (when-let [{:keys [owner loop-idx]} ctx]
                             (list 'writ.prove-ends-fuzz-test/record-loop!
                                   (list 'quote owner)
                                   (swap! loop-idx inc)))
                      body' (mapv inst body)]
                  (apply list 'loop bindings'
                         (concat (when mark [mark]) ['(writ.prove-ends-fuzz-test/tick!)] body')))
           let (let [[bindings & body] more
                     bindings' (instrument-bindings bindings inst)
                     body' (mapv inst body)]
                 (apply list 'let bindings' body'))
           fn (if (symbol? (first more))
                (let [[nm params & body] more]
                  (apply list 'fn nm params '(writ.prove-ends-fuzz-test/tick!) (mapv inst body)))
                (let [[params & body] more]
                  (apply list 'fn params '(writ.prove-ends-fuzz-test/tick!) (mapv inst body))))
           case (let [[scrut & rest-forms] more
                      has-default? (odd? (count rest-forms))
                      pairs (partition 2 (if has-default? (butlast rest-forms) rest-forms))
                      scrut' (inst scrut)
                      clauses (doall (mapcat (fn [[k v]] [k (inst v)]) pairs))]
                  (apply list 'case scrut'
                         (concat clauses (when has-default? [(inst (last rest-forms))]))))
           (apply list (mapv inst form))))
       (vector? form) (mapv inst form)
       (map? form) (into (empty form) (map (fn [[k v]] [(inst k) (inst v)])) form)
       (set? form) (into (empty form) (map inst) form)
       :else form))))

(defn- eval-sandbox!
  "Evaluate instrumented forms inside sandbox-ns, returning {:ok ns-obj} or
  {:error msg}."
  [forms]
  (try
    (let [ns-obj (or (find-ns sandbox-ns) (create-ns sandbox-ns))]
      (doseq [sym (keys (ns-interns ns-obj))]
        (ns-unmap ns-obj sym))
      (binding [*ns* ns-obj]
        (refer 'clojure.core)
        (doseq [f (rest forms)]
          (eval (instrument f))))
      {:ok ns-obj})
    (catch Throwable e
      {:error (str (type e) ": " (ex-message e))})))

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
   'Double [0.0 1.5 -1.5 1.0e30 -1.0e30]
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
   'Any [nil 0 -1 -10 1 10 1.5 1.0e30 -1.0e30 [] [1] [1 2 3] '() '(1 2) :a "ab" true false {} #{1}]})

(defn- cartesian-corners
  "Full-width Cartesian product of the first k elements from each pool in pools,
  capped at max-corners tuples."
  [pools k max-corners]
  (take max-corners
        (reduce (fn [acc pool]
                  (for [prefix acc, x (take k pool)]
                    (conj prefix x)))
                [[]]
                pools)))

(defn- sample-tuples
  "Concrete input tuples drawn from param-types (a seq of types), always
  covering full-width key corner values plus deterministic random combinations."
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
      (let [corners (cartesian-corners pools (if (= 2 n) 3 2) 32)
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

(defn- gen-direct-int-1arg [random]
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
               (chance? random 1 2) (list 'if g rec-call 0)
               :else (list 'if g 0 rec-call))]
    {:category :direct-int
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[n] body)]
     :calls [{:types {'n 'Nat} :form '(f n)}
             {:types {'n 'Int} :form '(f n)}
             {:types {'n 'Any} :form '(f n)}]}))

(defn- gen-direct-int-climb [random]
  (let [cmp (pick random '[< <= > >=])
        bound (pick random '[b 10 (max b 0) (min b 10)])
        step-a (pick random '[(inc a) (+ a 1) (+ a 2) a (dec a)])
        step-b (pick random '[b b b (inc b) (dec b) 0])
        test (if (contains? '#{< <=} cmp) (list cmp 'a bound) (list cmp bound 'a))
        body (if (chance? random 1 4)
               (list 'let ['d (list '- 'b 'a)] (list 'if (list 'pos? 'd) (list 'f step-a step-b) 0))
               (list 'if test (list 'f step-a step-b) 0))]
    {:category :direct-int
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[a b] body)]
     :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
             {:types {'a 'Int 'b 'Int} :form '(f a b)}
             {:types {'a 'Nat 'b 'Int} :form '(f a b)}]}))

(defn- gen-direct-int-lex [random]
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
               (list 'if ga (list 'f step-a1 step-b1) inner))]
    {:category :direct-int
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[a b] body)]
     :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
             {:types {'a 'Int 'b 'Int} :form '(f a b)}]}))

(defn- gen-direct-int-bigint [i]
  (let [variant (mod (quot i 5) 7)
        [body extra]
        (case variant
          0 ['(if (> n 9223372036854775800) (f (dec n)) 0)
             {'Nat [0 1 9223372036854775805 9223372036854775808N]
              'Int [-1 0 9223372036854775805 9223372036854775808N]}]
          1 ['(if (< n 9223372036854775807) (f (inc n)) 0)
             {'Nat [9223372036854775803 9223372036854775807 9223372036854775808N]
              'Int [9223372036854775803 9223372036854775807 9223372036854775808N]}]
          2 ['(if (pos? n) (f (quot n 2)) 0)
             {'Nat [0 1 100000000000000000000N]
              'Int [-100000000000000000000N -1 0 1 100000000000000000000N]}]
          3 ['(if (neg? n) (f (quot n 2)) 0)
             {'Nat [0 1 100000000000000000000N]
              'Int [-100000000000000000000N -1 0 1 100000000000000000000N]}]
          4 ['(if (= n 100000000000000000000N) 0 (f (dec n)))
             {'Nat [0 1 100000000000000000000N 100000000000000000005N]
              'Int [-1 0 100000000000000000000N]}]
          5 ['(if (> n 9223372036854775807) (f (dec n)) 0)
             {'Nat [0 9223372036854775807 9223372036854775810N]
              'Int [-1 9223372036854775807 9223372036854775810N]}]
          6 ['(if (>= n 100000000000000000000N) (f (- n 100000000000000000000N)) 0)
             {'Nat [0 100000000000000000000N 300000000000000000005N]
              'Int [-1 0 100000000000000000000N 300000000000000000005N]}])]
    {:category :direct-int
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[n] body)]
     :extra-samples extra
     :calls [{:types {'n 'Nat} :form '(f n)}
             {:types {'n 'Int} :form '(f n)}
             {:types {'n 'Any} :form '(f n)}
             {:types {'n 'Double} :form '(f n)}]}))

(defn- gen-direct-int [random i]
  (case (mod i 5)
    (0 1) (gen-direct-int-1arg random)
    2 (gen-direct-int-climb random)
    3 (gen-direct-int-lex random)
    4 (gen-direct-int-bigint i)))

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

(defn- gen-direct-coll-1arg [random]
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
        ty (pick random '[(Vec Nat) (Vec Int) (List Nat) (Seq Nat) (Maybe (Vec Nat))])]
    {:category :direct-coll
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[v] body)]
     :calls [{:types {'v ty} :form '(f v)}
             {:types {'v '(Vec Nat)} :form '(f v)}]}))

(defn- gen-direct-coll-index [random]
  (let [cmp (pick random '[< <=])
        step-v (pick random '[v v (rest v) (conj v 1)])
        step-i (pick random '[(inc i) (+ i 1) (+ i 2) i (dec i)])
        rec (pick random [(list 'f step-v step-i)
                          (list '+ (list 'nth 'v 'i) (list 'f step-v step-i))])
        body (list 'if (list cmp 'i (list 'count 'v)) rec 0)]
    {:category :direct-coll
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[v i] body)]
     :calls [{:types {'v '(Vec Nat) 'i 'Nat} :form '(f v i)}
             {:types {'v '(Vec Int) 'i 'Int} :form '(f v i)}]}))

(defn- gen-direct-coll-acc [random]
  (let [g (pick random '[(empty? v) (seq v) (nil? v)])
        step-v (pick random '[(rest v) (next v) (butlast v) (drop 1 v) (cons 1 v) v])
        step-acc (pick random '[(inc acc) (+ acc 1) acc])
        body (if (= 'seq (first g))
               (list 'if g (list 'f step-v step-acc) 'acc)
               (list 'if g 'acc (list 'f step-v step-acc)))]
    {:category :direct-coll
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[v acc] body)]
     :calls [{:types {'v '(Vec Nat) 'acc 'Nat} :form '(f v acc)}
             {:types {'v '(List Nat) 'acc 'Int} :form '(f v acc)}]}))

(defn- gen-direct-coll-lex [random]
  (let [gv (pick random '[(empty? v) (nil? v)])
        gn (pick random '[(pos? n) (zero? n) (= n 0)])
        step-v (pick random '[(rest v) (next v) (drop 1 v) v])
        next-n (pick random '[n 0 -1 (dec n) (inc n)])
        step-n (pick random '[(dec n) (- n 2) n (inc n)])
        inner (if (= 'pos? (first gn))
                (list 'if gn (list 'f 'v step-n) 0)
                (list 'if gn 0 (list 'f 'v step-n)))
        body (list 'if gv inner (list 'f step-v next-n))]
    {:category :direct-coll
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[v n] body)]
     :calls [{:types {'v '(Vec Nat) 'n 'Nat} :form '(f v n)}
             {:types {'v '(Vec Int) 'n 'Int} :form '(f v n)}]}))

(defn- gen-direct-coll [random i]
  (case (mod i 4)
    0 (gen-direct-coll-1arg random)
    1 (gen-direct-coll-index random)
    2 (gen-direct-coll-acc random)
    3 (gen-direct-coll-lex random)))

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
  (case (pick random [:rest-empty :next-nil :drop-empty :unchanged-empty :unchanged-bare :cons-trap :rest-nil-trap])
    :rest-empty (list 'if (list 'empty? 'v) 0 (list callee (list 'rest 'v)))
    :next-nil (list 'if (list 'nil? 'v) 0 (list callee (list 'next 'v)))
    :drop-empty (list 'if (list 'empty? 'v) 0 (list callee (list 'drop 1 'v)))
    :unchanged-empty (list 'if (list 'empty? 'v) 0 (list callee 'v))
    :unchanged-bare (list callee 'v)
    :cons-trap (list 'if (list 'empty? 'v) 0 (list callee (list 'cons 1 'v)))
    :rest-nil-trap (list 'if (list 'nil? 'v) 0 (list callee (list 'rest 'v)))))

(defn- gen-mutual-2fn-int [random]
  (let [two-arg? (chance? random 1 3)
        params (if two-arg? '[a b] '[n])
        f-body (cond
                 (and two-arg? (chance? random 1 2))
                 (list 'if '(pos? a)
                       (list 'g '(dec a) (pick random '[-1 0 b (dec b)]))
                       0)
                 (and (not two-arg?) (chance? random 1 4))
                 (list 'if '(pos? n)
                       (list 'if '(even? n) '(f (dec n)) '(g (dec n)))
                       0)
                 :else (mutual-int-branch random 'g params))
        g-body (if (and two-arg? (chance? random 1 2))
                 (list 'if (pick random '[(zero? b) (pos? b)])
                       (if (chance? random 1 2) 0 '(g a (dec b)))
                       '(if (pos? a) (f (dec a) b) (g a (dec b))))
                 (mutual-int-branch random 'f params))
        calls (if two-arg?
                [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
                 {:types {'a 'Int 'b 'Int} :form '(f a b)}]
                [{:types {'n 'Nat} :form '(f n)}
                 {:types {'n 'Int} :form '(f n)}
                 {:types {'n 'Nat} :form '(g n)}
                 {:types {'n 'Int} :form '(g n)}])]
    {:category :mutual
     :forms [(list 'ns sandbox-ns) '(declare g) (list 'defn 'f params f-body) (list 'defn 'g params g-body)]
     :calls calls}))

(defn- gen-mutual-2fn-coll [random]
  {:category :mutual
   :forms [(list 'ns sandbox-ns)
           '(declare g)
           (list 'defn 'f '[v] (mutual-coll-branch random 'g))
           (list 'defn 'g '[v] (mutual-coll-branch random 'f))]
   :calls [{:types {'v '(Vec Nat)} :form '(f v)}
           {:types {'v '(List Nat)} :form '(f v)}
           {:types {'v '(Vec Int)} :form '(g v)}]})

(defn- gen-mutual-3fn-int [random]
  (let [sub-cycle-trap? (chance? random 1 4)
        h-body (if sub-cycle-trap?
                 '(if (pos? n) (if (even? n) (g n) (f (dec n))) 0)
                 (mutual-int-branch random 'f '[n]))]
    {:category :mutual
     :forms [(list 'ns sandbox-ns)
             '(declare g h)
             (list 'defn 'f '[n] (mutual-int-branch random 'g '[n]))
             (list 'defn 'g '[n] (mutual-int-branch random 'h '[n]))
             (list 'defn 'h '[n] h-body)]
     :calls [{:types {'n 'Nat} :form '(f n)}
             {:types {'n 'Int} :form '(f n)}
             {:types {'n 'Nat} :form '(h n)}]}))

(defn- gen-mutual-3fn-coll [random]
  {:category :mutual
   :forms [(list 'ns sandbox-ns)
           '(declare g h)
           (list 'defn 'f '[v] (mutual-coll-branch random 'g))
           (list 'defn 'g '[v] (mutual-coll-branch random 'h))
           (list 'defn 'h '[v] (mutual-coll-branch random 'f))]
   :calls [{:types {'v '(Vec Nat)} :form '(f v)}
           {:types {'v '(List Nat)} :form '(g v)}]})

(defn- gen-mutual-permuted [random]
  (let [shrink-f? (chance? random 3 4)
        trap-g? (chance? random 1 4)
        f-body (if shrink-f?
                 '(if (pos? a) (g b (dec a)) 0)
                 '(if (pos? a) (g b a) 0))
        g-body (if trap-g?
                 '(if (pos? y) (f (inc y) x) 0)
                 '(if (pos? y) (f y x) 0))]
    {:category :mutual
     :forms [(list 'ns sandbox-ns)
             '(declare g)
             (list 'defn 'f '[a b] f-body)
             (list 'defn 'g '[x y] g-body)]
     :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
             {:types {'a 'Int 'b 'Int} :form '(f a b)}]}))

(defn- gen-mutual [random i]
  (case (mod i 4)
    0 (gen-mutual-2fn-int random)
    1 (gen-mutual-2fn-coll random)
    2 (if (chance? random 2 3)
        (gen-mutual-3fn-int random)
        (gen-mutual-3fn-coll random))
    3 (gen-mutual-permuted random)))

;; --- category 4: loop/recur ---------------------------------------------------------

(defn- gen-loop-single-int [random]
  (let [pattern (pick random [:down :down-sub :climb :climb-2 :quot :zero-down :spin-up :spin-same :moving-goalpost])
        init-acc (pick random '[0 1 2])
        [params body calls]
        (case pattern
          :down ['[n]
                 (list 'loop ['i 'n 'acc init-acc]
                       (list 'if (pick random '[(pos? i) (> i 0) (>= i 1)])
                             '(recur (dec i) (inc acc))
                             'acc))
                 [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :down-sub ['[n]
                     (list 'loop ['i 'n 'acc init-acc]
                           (list 'if (pick random '[(>= i 2) (> i 1)])
                                 '(recur (- i 2) (+ acc 2))
                                 'acc))
                     [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :climb ['[n]
                  (list 'loop ['i 0 'acc init-acc]
                        (list 'if (pick random '[(< i n) (<= i n)])
                              '(recur (inc i) (+ acc i))
                              'acc))
                  [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :climb-2 ['[n]
                    (list 'loop ['i 0] (list 'if '(< i n) '(recur (+ i 2)) 'i))
                    [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :quot ['[n]
                 (list 'loop ['i 'n 'acc init-acc] '(if (pos? i) (recur (quot i 2) (inc acc)) acc))
                 [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :zero-down ['[n]
                      (list 'loop ['i 'n 'acc init-acc] '(if (zero? i) acc (recur (dec i) (inc acc))))
                      [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :spin-up ['[n]
                    '(loop [i n] (if (pos? i) (recur (inc i)) 0))
                    [{:types {'n 'Nat} :form '(f n)} {:types {'n 'Int} :form '(f n)}]]
          :spin-same ['[n]
                      '(loop [i 0] (if (< i n) (recur i) 0))
                      [{:types {'n 'Nat} :form '(f n)}]]
          :moving-goalpost ['[n]
                            '(loop [i 0 lim n] (if (< i lim) (recur (inc i) (inc lim)) i))
                            [{:types {'n 'Nat} :form '(f n)}]])]
    {:category :loop
     :forms [(list 'ns sandbox-ns) (list 'defn 'f params body)]
     :calls calls}))

(defn- gen-loop-coll [random]
  (let [g (pick random '[(empty? xs) (seq xs) (nil? xs)])
        step (pick random '[(rest xs) (next xs) (butlast xs) (drop 1 xs) (cons 1 xs) xs])
        body (if (chance? random 1 3)
               (let [cmp (pick random '[< <=])
                     si (pick random '[(inc i) i (dec i)])]
                 (list 'loop '[i 0 acc 0]
                       (list 'if (list cmp 'i '(count v))
                             (list 'recur si '(+ acc (nth v i)))
                             'acc)))
               (if (= 'seq (first g))
                 (list 'loop '[xs v k 0] (list 'if g (list 'recur step '(inc k)) 'k))
                 (list 'loop '[xs v k 0] (list 'if g 'k (list 'recur step '(inc k))))))]
    {:category :loop
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[v] body)]
     :calls [{:types {'v '(Vec Nat)} :form '(f v)}
             {:types {'v '(List Nat)} :form '(f v)}]}))

(defn- gen-loop-multi-binding [i]
  (let [variant (mod (quot i 5) 5)
        [params body calls]
        (case variant
          0 ['[x y]
             '(loop [a x b y] (if (pos? a) (recur b a) 0))
             [{:types {'x 'Nat 'y 'Nat} :form '(f x y)}]]
          1 ['[x y]
             '(loop [a x b y] (if (pos? b) (recur a (dec b)) a))
             [{:types {'x 'Nat 'y 'Nat} :form '(f x y)} {:types {'x 'Int 'y 'Int} :form '(f x y)}]]
          2 ['[x y]
             '(loop [a x b y] (if (pos? b) (recur (inc a) (dec b)) a))
             [{:types {'x 'Nat 'y 'Nat} :form '(f x y)}]]
          3 ['[n]
             '(loop [j n i 0]
                (if (pos? j)
                  (recur (dec j) -1)
                  (if (zero? i) 0 (recur j (dec i)))))
             [{:types {'n 'Nat} :form '(f n)}]]
          4 ['[x y]
             '(loop [a x b y]
                (if (pos? a)
                  (recur (dec a) b)
                  (if (pos? b) (recur a (dec b)) 0)))
             [{:types {'x 'Nat 'y 'Nat} :form '(f x y)} {:types {'x 'Int 'y 'Int} :form '(f x y)}]])]
    {:category :loop
     :forms [(list 'ns sandbox-ns) (list 'defn 'f params body)]
     :calls calls}))

(defn- gen-loop-nested [random]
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
                             'acc))))]
    {:category :loop
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[n m] body)]
     :calls [{:types {'n 'Nat 'm 'Nat} :form '(f n m)}
             {:types {'n 'Int 'm 'Int} :form '(f n m)}]}))

(defn- gen-loop-tail-recur [random]
  (let [ga (pick random '[(pos? a) (zero? a) (< a b)])
        step-a (pick random '[(dec a) (- a 2) (inc a) (+ a 2) a])
        step-b (pick random '[b (inc b) (dec b)])
        body (if (= 'zero? (first ga))
               (list 'if ga 0 (list 'recur step-a step-b))
               (list 'if ga (list 'recur step-a step-b) 0))]
    {:category :loop
     :forms [(list 'ns sandbox-ns) (list 'defn 'f '[a b] body)]
     :calls [{:types {'a 'Nat 'b 'Nat} :form '(f a b)}
             {:types {'a 'Int 'b 'Int} :form '(f a b)}]}))

(defn- gen-loop [random i]
  (case (mod i 5)
    0 (gen-loop-single-int random)
    1 (gen-loop-coll random)
    2 (gen-loop-multi-binding i)
    3 (gen-loop-nested random)
    4 (gen-loop-tail-recur random)))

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

(def ^:private ho-fixture-names
  (into #{} (map #(symbol (str sandbox-ns) (str (second %)))) ho-base-fns))

(defn- gen-ho-closed-cb [random]
  (let [cb (pick random '[inc pos? down spins spin
                          (fn [x] (inc (down x)))
                          (fn [x] (spins (dec x)))
                          (fn [x] (spin (inc x)))
                          (comp inc down)
                          (comp inc spins)
                          (comp inc spin)])
        call-kind (pick random [:over :over0 :each :apply-n :call-cb :map-reduce])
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
    {:category :higher-order
     :forms (into [(list 'ns sandbox-ns)] ho-base-fns)
     :fixture-names ho-fixture-names
     :calls calls}))

(defn- gen-ho-capturing-cb [random]
  (let [inner (pick random '[(+ k (down x)) (+ k (spins x)) (+ k (spin x)) (+ k x) (spins (- x k))])
        cb (list 'fn '[x] inner)
        ho (pick random [:each :over :mapv :fold])
        calls (case ho
                :each [{:types {'k 'Nat 'v '(Vec Nat)} :form (list 'each cb 'v)}
                       {:types {'k 'Int 'v '(Vec Int)} :form (list 'each cb 'v)}]
                :over [{:types {'k 'Nat 'n 'Nat} :form (list 'over cb 'n)}
                       {:types {'k 'Int 'n 'Int} :form (list 'over cb 'n)}]
                :mapv [{:types {'k 'Nat 'v '(Vec Nat)} :form (list 'mapv cb 'v)}
                       {:types {'k 'Int 'v '(Vec Int)} :form (list 'mapv cb 'v)}]
                :fold [{:types {'k 'Nat 'v '(Vec Nat)}
                        :form (list 'fold-v (list 'fn '[a x] (list '+ 'a inner)) 0 'v)}])]
    {:category :higher-order
     :forms (into [(list 'ns sandbox-ns)] ho-base-fns)
     :fixture-names ho-fixture-names
     :calls calls}))

(defn- gen-ho-returned-fn [random]
  (let [ret-body (pick random '[(+ k (down x)) (+ k (spins x)) (+ k (spin x)) (+ k x)])
        forms (into [(list 'ns sandbox-ns)]
                    (concat ho-base-fns
                            [(list 'defn 'mk '[k] (list 'fn '[x] ret-body))
                             (list 'defn 'use-mk '[k v] (list 'let ['cb (list 'fn '[x] ret-body)]
                                                              '(each cb v)))
                             (list 'defn 'use-mk-n '[k n] '(over (mk k) n))]))]
    {:category :higher-order
     :forms forms
     :fixture-names ho-fixture-names
     :calls [{:types {'k 'Nat 'v '(Vec Nat)} :form '(use-mk k v)}
             {:types {'k 'Int 'v '(Vec Int)} :form '(use-mk k v)}
             {:types {'k 'Nat 'n 'Nat} :form '(use-mk-n k n)}]}))

(defn- gen-ho-trap [i]
  (let [variant (mod (quot i 6) 5)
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
             [{:types {'n 'Nat} :form '(sa sb sa n)}]])]
    {:category :higher-order
     :forms (into [(list 'ns sandbox-ns)] (concat ho-base-fns extra-defs))
     :fixture-names ho-fixture-names
     :calls calls}))

(defn- gen-ho-recursive-coll [random]
  (let [guard (pick random '[(empty? v) (seq v) (nil? v)])
        step (pick random '[(rest v) (next v) (drop 1 v) v (cons 1 v)])
        comb (pick random '[+ *])
        base (pick random '[0 1 2])
        ho-body (if (= 'seq (first guard))
                  (list 'if guard (list comb '(cb (first v)) (list 'f 'cb step)) base)
                  (list 'if guard base (list comb '(cb (first v)) (list 'f 'cb step))))
        cb (pick random '[inc down spins spin (fn [x] (inc x))])]
    {:category :higher-order
     :forms (into [(list 'ns sandbox-ns)]
                  (concat ho-base-fns [(list 'defn 'f '[cb v] ho-body)]))
     :fixture-names ho-fixture-names
     :calls [{:types {'v '(Vec Nat)} :form (list 'f cb 'v)}
             {:types {'v '(Vec Int)} :form (list 'f cb 'v)}]}))

(defn- gen-ho-recursive-int [random]
  (let [guard (pick random '[(pos? n) (zero? n) (>= n 2)])
        step (pick random '[(dec n) (- n 2) (inc n) n])
        init (pick random '[0 1])
        rec-expr (list 'f 'cb step '(cb acc))
        ho-body (if (= 'zero? (first guard))
                  (list 'if guard 'acc rec-expr)
                  (list 'if guard rec-expr 'acc))
        cb (pick random '[inc down spins spin (fn [x] (+ x 2))])]
    {:category :higher-order
     :forms (into [(list 'ns sandbox-ns)]
                  (concat ho-base-fns [(list 'defn 'f '[cb n acc] ho-body)]))
     :fixture-names ho-fixture-names
     :calls [{:types {'n 'Nat} :form (list 'f cb 'n init)}
             {:types {'n 'Int} :form (list 'f cb 'n init)}]}))

(defn- gen-higher-order [random i]
  (case (mod i 6)
    0 (gen-ho-closed-cb random)
    1 (gen-ho-capturing-cb random)
    2 (gen-ho-returned-fn random)
    3 (gen-ho-trap i)
    4 (gen-ho-recursive-coll random)
    5 (gen-ho-recursive-int random)))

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
  running it on concrete finite inputs of (:ends d) must not loop.
  Returns {:executed? bool :failure map-or-nil}."
  [random {:keys [ns-obj q d extra-samples forms]}]
  (let [ends (:ends d)
        nm (symbol (name q))
        v (ns-resolve ns-obj nm)]
    (if-not (and v (bound? v))
      {:executed? false
       :failure {:where :with-ends-resolve :fn q :ends ends :forms forms}}
      (let [f @v
            arity (count ends)
            tuples (sample-tuples random ends extra-samples)
            _ (reset! executed-loops #{})
            failure (some (fn [vs]
                            (is (= (count vs) arity)
                                (str "sample tuple arity mismatch for " q ": " (pr-str vs) " vs " ends))
                            (if (not= (count vs) arity)
                              {:where :with-ends-arity :fn q :ends ends :args vs :forms forms}
                              (let [res (run-call f vs)]
                                (when (:loop res)
                                  {:where :with-ends :fn q :ends ends :args vs :result res :forms forms}))))
                          tuples)
            ok? (and (nil? failure) (boolean (seq tuples)))]
        {:executed? ok?
         :executed-loops (if ok? @executed-loops #{})
         :failure failure}))))

(defn- check-returns-call
  "Check goal-returns? on a call site; if accepted, compile and execute it on
  concrete inputs of its parameter types and fail loudly on compile errors,
  non-termination, or any throw."
  [random {:keys [known ns-res call extra-samples forms]}]
  (let [{:keys [types form]} call
        vars (vec (keys types))
        term (term-of (:own known) forms vars form)]
    (when (and term
               (returns/goal-returns? (rw/context (assoc known :types types :fuel 20000)) #{} term))
      (if-let [err (:error @ns-res)]
        {:executed? false
         :failure {:where :sandbox-eval :form form :types types :error err :forms forms}}
        (let [ns-obj (:ok @ns-res)
              compiled (try
                         {:ok (binding [*ns* ns-obj]
                                (eval (list 'fn vars (instrument form))))}
                         (catch Throwable e
                           {:error (str (type e) ": " (ex-message e))}))]
          (if-let [err (:error compiled)]
            {:executed? false
             :failure {:where :compile-call :form form :types types :error err :forms forms}}
            (let [tuples (sample-tuples random (mapv types vars) extra-samples)
                  _ (reset! executed-loops #{})
                  failure (some (fn [vs]
                                  (let [res (run-call (:ok compiled) vs)]
                                    (when (or (:loop res) (:throws res))
                                      {:where :goal-returns? :form form :types types :args vs
                                       :result res :forms forms})))
                                tuples)
                  ok? (and (nil? failure) (boolean (seq tuples)))]
              {:executed? ok?
               :executed-loops (if ok? @executed-loops #{})
               :key [forms form types]
               :failure failure})))))))

(defn- loop-owner
  "For a lifted loop helper symbol like ns/f$loop0, return its top-level owner
  symbol ns/f; nil for non-loop symbols."
  [q]
  (let [s (name q)
        idx (.indexOf ^String s "$loop")]
    (when (pos? idx)
      (symbol (namespace q) (subs s 0 idx)))))

(defn- loop-suffix
  "Numeric suffix N of a lifted loop helper symbol ns/f$loopN."
  [q]
  (let [s (name q)
        idx (.indexOf ^String s "$loop")]
    (when (pos? idx)
      (Long/parseLong (subs s (+ idx 5))))))

(defn- loop-index-map
  "Map each lifted ns/f$loopN helper symbol in `defs` to [owner idx] in
  translation order (sorted by numeric suffix within each owner)."
  [defs]
  (into {}
        (for [[owner qs] (group-by loop-owner (filter loop-owner (keys defs)))
              [idx q] (map-indexed vector (sort-by loop-suffix qs))]
          [q [owner idx]])))

(defn- run-ends-checks [random {:keys [ns-res ends-defs fixture-names extra-samples forms]}]
  (if (empty? ends-defs)
    {:executed-keys #{} :executed-loops #{} :failures []}
    (if-let [err (:error @ns-res)]
      {:executed-keys #{} :executed-loops #{}
       :failures [{:where :sandbox-eval :error err :forms forms}]}
      (let [ns-obj (:ok @ns-res)]
        (reduce (fn [acc [q d]]
                  (let [{:keys [executed? executed-loops failure]}
                        (check-ends-def random {:ns-obj ns-obj :q q :d d
                                                :extra-samples extra-samples :forms forms})]
                    (cond-> acc
                      (and executed? (not (contains? fixture-names q)))
                      (update :executed-keys conj [forms q])
                      executed? (update :executed-loops into executed-loops)
                      failure (update :failures conj failure))))
                {:executed-keys #{} :executed-loops #{} :failures []}
                ends-defs)))))

(defn- strip-strict
  "Replace (writ.prove.term/strict init body) with (do init body) for sandbox eval."
  [form]
  (walk/postwalk #(if (and (seq? %) (= 'writ.prove.term/strict (first %)))
                    (apply list 'do (rest %))
                    %)
                 form))

(defn- check-loop-end
  "Execute one compiled lifted $loop helper q on concrete sample tuples drawn
  from (:ends d), verifying it enters at least once and never loops."
  [random {:keys [ns-obj q d entry extra-samples forms]}]
  (let [ends (:ends d)
        [owner idx] entry
        nm (symbol (name q))
        v (ns-resolve ns-obj nm)]
    (if-not (and v (bound? v))
      {:executed? false
       :executed-loops #{}
       :failure {:where :with-ends-loop-resolve :fn q :ends ends :forms forms}}
      (let [f @v
            arity (count ends)
            tuples (sample-tuples random ends extra-samples)
            _ (reset! executed-loops #{})
            failure (some (fn [vs]
                            (is (= (count vs) arity)
                                (str "sample tuple arity mismatch for " q ": " (pr-str vs) " vs " ends))
                            (if (not= (count vs) arity)
                              {:where :with-ends-loop-arity :fn q :ends ends :args vs :forms forms}
                              (let [res (run-call f vs)]
                                (when (:loop res)
                                  {:where :with-ends-loop :fn q :ends ends :args vs :result res :forms forms}))))
                          tuples)
            ran @executed-loops
            entered? (contains? ran [owner idx])
            ok? (and (nil? failure) (boolean (seq tuples)) entered?)]
        {:executed? ok?
         :executed-loops ran
         :failure (or failure
                      (when-not ok?
                        {:where :unexecuted-loop-ends :fn q :ends ends :forms forms}))}))))

(defn- run-loop-ends-checks
  "Compile and execute every accepted lifted $loop helper directly in sandbox-ns
  against concrete sample inputs of its (:ends d) domain."
  [random {:keys [ns-res loop-ends loop-idx-of fixture-names extra-samples forms]}]
  (if (empty? loop-ends)
    {:executed-keys #{} :executed-loops #{} :failures []}
    (if-let [err (:error @ns-res)]
      {:executed-keys #{} :executed-loops #{}
       :failures [{:where :sandbox-eval :error err :forms forms}]}
      (let [ns-obj (:ok @ns-res)
            compiled
            (try
              (binding [*ns* ns-obj]
                (eval (cons 'declare (map (comp symbol name first) loop-ends)))
                (doseq [[q d] loop-ends
                        :let [[owner idx] (get loop-idx-of q)
                              body (instrument (strip-strict (t/show (:body d))))]]
                  (eval (list 'defn (symbol (name q)) (:params d)
                              (list 'writ.prove-ends-fuzz-test/record-loop! (list 'quote owner) idx)
                              '(writ.prove-ends-fuzz-test/tick!)
                              body))))
              {:ok true}
              (catch Throwable e
                {:error (str (type e) ": " (ex-message e))}))]
        (if-let [err (:error compiled)]
          {:executed-keys #{} :executed-loops #{}
           :failures [{:where :compile-loop-ends :error err :forms forms}]}
          (reduce (fn [acc [q d]]
                    (let [entry (get loop-idx-of q)
                          owner (loop-owner q)
                          {:keys [executed? executed-loops failure]}
                          (check-loop-end random {:ns-obj ns-obj :q q :d d :entry entry
                                                  :extra-samples extra-samples :forms forms})]
                      (cond-> acc
                        (and executed? owner (not (contains? fixture-names owner)))
                        (update :executed-keys conj [forms q])
                        true (update :executed-loops into executed-loops)
                        failure (update :failures conj failure))))
                  {:executed-keys #{} :executed-loops #{} :failures []}
                  loop-ends))))))

(defn- run-case
  "Check one generated case against with-ends (including every accepted lifted
  $loop helper) and goal-returns?. Only cleanly executed cases count toward
  coverage, and any accepted lifted $loop helper that escapes execution fails."
  [random {:keys [forms sigs calls extra-samples fixture-names]}]
  (let [[defs own] (prover/definitions [[sandbox-ns forms]] (or sigs {}))
        known {:defs defs :own own :tenv {} :target sandbox-ns :allow-vacuous true
               :return-cache (atom [])}
        fixture-names (or fixture-names #{})
        top-names (set (keep #(when (and (seq? %) (= 'defn (first %)))
                                (symbol (str sandbox-ns) (str (second %))))
                             forms))
        ends-defs (filter (fn [[q d]] (and (contains? top-names q) (:ends d))) defs)
        loop-ends (filter (fn [[q d]] (and (loop-owner q) (:ends d))) defs)
        loop-idx-of (loop-index-map defs)
        ns-res (delay (eval-sandbox! forms))
        {ends-keys :executed-keys ends-loops :executed-loops failures :failures}
        (run-ends-checks random {:ns-res ns-res :ends-defs ends-defs :fixture-names fixture-names
                                 :extra-samples extra-samples :forms forms})
        {direct-loop-runs :executed-loops loop-failures :failures}
        (run-loop-ends-checks random {:ns-res ns-res :loop-ends loop-ends :loop-idx-of loop-idx-of
                                      :fixture-names fixture-names :extra-samples extra-samples :forms forms})
        call-results (vec (keep #(check-returns-call random {:known known :ns-res ns-res :call %
                                                             :extra-samples extra-samples :forms forms})
                                calls))
        ret-keys (into #{} (keep #(when (:executed? %) (:key %))) call-results)
        ret-failures (vec (keep :failure call-results))
        ran-loops (into (into ends-loops direct-loop-runs) (mapcat :executed-loops) call-results)
        accepted-loop-keys (into #{} (keep (fn [[q _]]
                                             (let [owner (loop-owner q)]
                                               (when (and owner (not (contains? fixture-names owner)))
                                                 [forms q]))))
                                 loop-ends)
        loop-keys (into #{} (keep (fn [[q _]]
                                    (let [owner (loop-owner q)
                                          entry (get loop-idx-of q)]
                                      (when (and owner entry
                                                 (not (contains? fixture-names owner))
                                                 (contains? ran-loops entry))
                                        [forms q]))))
                        loop-ends)
        failed-loop-qs (set (keep :fn loop-failures))
        missed-loop-failures
        (if (seq (filter #(#{:sandbox-eval :compile-loop-ends} (:where %)) loop-failures))
          []
          (vec (for [[q d] loop-ends
                     :let [entry (get loop-idx-of q)]
                     :when (and (not (contains? failed-loop-qs q))
                                (not (and entry (contains? ran-loops entry))))]
                 {:where :unexecuted-loop-ends :fn q :ends (:ends d) :forms forms})))]
    {:ends-keys ends-keys
     :accepted-loop-ends-keys accepted-loop-keys
     :loop-ends-keys loop-keys
     :returns-keys ret-keys
     :failures (vec (concat failures loop-failures missed-loop-failures ret-failures))}))

(defn- fuzz-category
  "Run n seeded cases of a category generator, deduplicating executed coverage
  keys so repeated fixtures cannot inflate acceptance counts."
  [seed n gen-fn]
  (let [random (java.util.Random. seed)]
    (reduce (fn [acc i]
              (let [case-map (gen-fn random i)
                    {:keys [ends-keys accepted-loop-ends-keys loop-ends-keys returns-keys failures]}
                    (run-case random case-map)]
                (-> acc
                    (update :ends-keys into ends-keys)
                    (update :accepted-loop-ends-keys into accepted-loop-ends-keys)
                    (update :loop-ends-keys into loop-ends-keys)
                    (update :returns-keys into returns-keys)
                    (update :failures into (map #(assoc % :seed seed :index i) failures)))))
            {:failures [] :ends-keys #{} :accepted-loop-ends-keys #{} :loop-ends-keys #{} :returns-keys #{}}
            (range n))))

;; --- tests --------------------------------------------------------------------------

(deftest direct-int-termination-fuzz
  (let [{:keys [failures ends-keys accepted-loop-ends-keys loop-ends-keys returns-keys]}
        (fuzz-category 31301 150 gen-direct-int)]
    (is (= [] (vec (take 5 failures))))
    (is (= accepted-loop-ends-keys loop-ends-keys))
    (testing "non-vacuous distinct execution coverage"
      (is (<= 20 (count ends-keys)))
      (is (<= 20 (count returns-keys))))))

(deftest direct-coll-termination-fuzz
  (let [{:keys [failures ends-keys accepted-loop-ends-keys loop-ends-keys returns-keys]}
        (fuzz-category 31302 140 gen-direct-coll)]
    (is (= [] (vec (take 5 failures))))
    (is (= accepted-loop-ends-keys loop-ends-keys))
    (testing "non-vacuous distinct execution coverage"
      (is (<= 15 (count ends-keys)))
      (is (<= 15 (count returns-keys))))))

(deftest mutual-recursion-termination-fuzz
  (let [{:keys [failures ends-keys accepted-loop-ends-keys loop-ends-keys returns-keys]}
        (fuzz-category 31303 150 gen-mutual)]
    (is (= [] (vec (take 5 failures))))
    (is (= accepted-loop-ends-keys loop-ends-keys))
    (testing "non-vacuous distinct execution coverage"
      (is (<= 15 (count ends-keys)))
      (is (<= 15 (count returns-keys))))))

(deftest loop-recur-termination-fuzz
  (let [{:keys [failures ends-keys accepted-loop-ends-keys loop-ends-keys returns-keys]}
        (fuzz-category 31304 110 gen-loop)]
    (is (= [] (vec (take 5 failures))))
    (is (= accepted-loop-ends-keys loop-ends-keys)
        "every accepted lifted $loop helper must be entered and executed")
    (testing "non-vacuous distinct execution coverage (defn-recur, lifted $loop helpers, and goal-returns?)"
      (is (<= 5 (count ends-keys)))
      (is (<= 15 (count loop-ends-keys)))
      (is (<= 15 (count returns-keys))))))

(deftest higher-order-termination-fuzz
  (let [{:keys [failures ends-keys accepted-loop-ends-keys loop-ends-keys returns-keys]}
        (fuzz-category 31305 150 gen-higher-order)]
    (is (= [] (vec (take 5 failures))))
    (is (= accepted-loop-ends-keys loop-ends-keys))
    (testing "non-vacuous distinct execution coverage without fixture inflation"
      (is (<= 15 (count ends-keys)))
      (is (<= 20 (count returns-keys))))))

(deftest deliberate-non-terminating-traps-are-rejected-and-loop
  (let [traps
        [{:name "direct-int-spin"
          :forms [(list 'ns sandbox-ns) '(defn f [n] (if (pos? n) (f (inc n)) 0))]
          :call {:types {'n 'Nat} :form '(f n)}
          :fn 'f :witness [1] :expect-nil-ends? true}
         {:name "large-double-dec-fixed-point"
          :forms [(list 'ns sandbox-ns) '(defn f [n] (if (> n 100000000000000000000N) (f (dec n)) 0))]
          :call {:types {'n 'Any} :form '(f n)}
          :fn 'f :witness [1.0e30] :expect-ends '[Int]}
         {:name "nat-let-alias-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f [a b c]
                     (let [z b]
                       (if (pos? a)
                         (f (dec a) -1 z)
                         (if (zero? c) 0 (f a b (dec c))))))]
          :call {:types {'a 'Nat 'b 'Nat 'c 'Nat} :form '(f a b c)}
          :fn 'f :witness [2 0 0] :expect-nil-ends? true}
         {:name "mutual-climb-vs-decrease-cycle"
          :forms [(list 'ns sandbox-ns)
                  '(declare g)
                  '(defn f [i b] (if (< i b) (g (inc i) b) 0))
                  '(defn g [i b] (if (zero? i) 0 (f (dec i) b)))]
          :call {:types {'i 'Nat 'b 'Nat} :form '(f i b)}
          :fn 'f :witness [0 1] :expect-nil-ends? true}
         {:name "direct-coll-grow"
          :forms [(list 'ns sandbox-ns) '(defn f [v] (if (empty? v) 0 (f (cons 1 v))))]
          :call {:types {'v '(Vec Nat)} :form '(f v)}
          :fn 'f :witness [[1]] :expect-nil-ends? true}
         {:name "some-rest-trap"
          :forms [(list 'ns sandbox-ns) '(defn f [xs] (if (some? (rest xs)) (f (rest xs)) 0))]
          :call {:types {'xs '(Vec Nat)} :form '(f xs)}
          :fn 'f :witness [[]] :expect-nil-ends? true}
         {:name "loop-moving-goalpost"
          :forms [(list 'ns sandbox-ns) '(defn f [n] (loop [i 0 lim n] (if (< i lim) (recur (inc i) (inc lim)) i)))]
          :call {:types {'n 'Nat} :form '(f n)}
          :fn 'f :witness [1] :expect-nil-ends? true}
         {:name "nested-loop-nat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f [n]
                     (loop [a n b 0]
                       (if (pos? a)
                         (recur (dec a) -1)
                         (loop [c b] (if (zero? c) 0 (recur (dec c)))))))]
          :call {:types {'n 'Nat} :form '(f n)}
          :fn 'f :witness [1] :expect-nil-ends? false}
         {:name "higher-order-self-app"
          :forms [(list 'ns sandbox-ns) '(defn self-app [cb n] (if (pos? n) (cb cb n) 0))]
          :call {:types {'n 'Nat} :form '(self-app self-app n)}
          :eval-form '(fn [n] (self-app self-app n)) :witness [1] :expect-nil-ends? true}
         {:name "inexact-branch-merge-nonnil-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f [x] (if (some? (if (nil? x) (rest x) x)) (f (first x)) 0))]
          :call {:types {'x 'Any} :form '(f x)}
          :fn 'f :witness [nil] :expect-nil-ends? true}
         {:name "loop-rebind-finite-to-repeat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f []
                     (loop [n 1 xs []]
                       (if (pos? n)
                         (recur (dec n) (repeat 1))
                         (if (seq xs) (recur n (rest xs)) 0))))]
          :call {:types {} :form '(f)}
          :fn 'f :witness [] :expect-nil-ends? false}
         {:name "defn-rebind-finite-to-range-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f [n xs]
                     (if (pos? n)
                       (f (dec n) (range))
                       (if (seq xs) (f n (rest xs)) 0)))]
          :call {:types {'n 'Nat 'xs '(Vec Nat)} :form '(f n xs)}
          :fn 'f :witness [1 []] :expect-nil-ends? true}
         {:name "defn-rebind-finite-to-repeat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f [n xs]
                     (if (pos? n)
                       (f (dec n) (repeat 1))
                       (if (seq xs) (f n (rest xs)) 0)))]
          :call {:types {'n 'Nat 'xs '(Vec Nat)} :form '(f n xs)}
          :fn 'f :witness [1 []] :expect-nil-ends? true}
         {:name "mutual-rebind-finite-to-repeat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(declare g)
                  '(defn f [n xs]
                     (if (pos? n)
                       (g (dec n) (repeat 1))
                       (if (seq xs) (f n (rest xs)) 0)))
                  '(defn g [n xs]
                     (if (seq xs) (f n (rest xs)) 0))]
          :call {:types {'n 'Nat 'xs '(Vec Nat)} :form '(f n xs)}
          :fn 'f :witness [1 []] :expect-nil-ends? true}
         {:name "keep-returning-repeat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f []
                     (loop [xs (first (keep (fn [x] (repeat x)) [1]))]
                       (if (seq xs) (recur (rest xs)) 0)))]
          :call {:types {} :form '(f)}
          :fn 'f :witness [] :expect-nil-ends? false}
         {:name "unary-min-repeat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f []
                     (loop [xs (first [(min (repeat 1))])]
                       (if (seq xs) (recur (rest xs)) 0)))]
          :call {:types {} :form '(f)}
          :fn 'f :witness [] :expect-nil-ends? false}
         {:name "unary-max-repeat-trap"
          :forms [(list 'ns sandbox-ns)
                  '(defn f []
                     (loop [xs (first [(max (repeat 1))])]
                       (if (seq xs) (recur (rest xs)) 0)))]
          :call {:types {} :form '(f)}
          :fn 'f :witness [] :expect-nil-ends? false}
         {:name "external-qualified-xs-finite-trap"
          :forms [(list 'ns sandbox-ns)
                  (list 'defn 'f '[n xs]
                        (list 'if '(pos? n)
                              (list 'f '(dec n) (symbol (str external-ns) "xs"))
                              '(if (seq xs) (f n (rest xs)) 0)))]
          :call {:types {'n 'Nat 'xs '(Vec Nat)} :form '(f n xs)}
          :fn 'f :witness [1 []] :expect-nil-ends? true
          :ext-defs {'xs '(repeat 1)}}
         {:name "mutual-external-qualified-x-trap"
          :forms [(list 'ns sandbox-ns)
                  '(declare g)
                  (list 'defn 'f '[x]
                        (list 'g (symbol (str external-ns) "x")))
                  '(defn g [x]
                     (if (pos? x) (f (dec x)) 0))]
          :call {:types {'x 'Nat} :form '(f x)}
          :fn 'f :witness [2] :expect-nil-ends? true
          :ext-defs {'x 2}}
         {:name "shadowed-same-ns-global-trap"
          :forms [(list 'ns sandbox-ns)
                  '(def x 2)
                  (list 'defn 'f '[x]
                        (list 'if '(pos? x) (list 'f (list 'dec (symbol (str sandbox-ns) "x"))) 0))]
          :call {:types {'x 'Nat} :form '(f x)}
          :fn 'f :witness [2] :expect-nil-ends? true
          :check-book-reject? true}]]
    (doseq [{:keys [name forms call fn eval-form witness expect-nil-ends? expect-ends check-book-reject? ext-defs]} traps]
      (testing name
        (let [[defs own] (prover/definitions [[sandbox-ns forms]] {})
              known {:defs defs :own own :tenv {} :target sandbox-ns :allow-vacuous true
                     :return-cache (atom [])}
              vars (vec (keys (:types call)))
              term (term-of own forms vars (:form call))
              ext-ns-obj (when ext-defs
                           (let [ns-obj (or (find-ns external-ns) (create-ns external-ns))]
                             (binding [*ns* ns-obj]
                               (refer 'clojure.core)
                               (doseq [[k v] ext-defs]
                                 (eval (list 'def k v))))
                             ns-obj))]
          (try
            (let [ns-res (eval-sandbox! forms)]
              (is (:ok ns-res) (pr-str ns-res))
              (when check-book-reject?
                (is (thrown? clojure.lang.ExceptionInfo
                             (binding [ck/*affine* false ck/*descend-all* true]
                               (book/check-book forms)))
                    (str name " must be rejected by writ.book/check-book")))
              (when expect-nil-ends?
                (is (every? #(nil? (:ends %)) (vals defs))
                    (str name " unexpectedly got :ends: " (pr-str defs))))
              (when expect-ends
                (is (= expect-ends (:ends (defs (symbol (str sandbox-ns) (clojure.core/name fn)))))
                    (str name " got unexpected :ends")))
              (is (some? term) (str name " failed to translate via term-of"))
              (when term
                (is (not (returns/goal-returns? (rw/context (assoc known :types (:types call) :fuel 20000)) #{} term))
                    (str name " was unexpectedly accepted by goal-returns?")))
              (let [callable (if eval-form
                               (binding [*ns* (:ok ns-res)] (eval (instrument eval-form)))
                               @(ns-resolve (:ok ns-res) fn))
                    res (run-call callable witness)]
                (is (= :step-limit (:loop res))
                    (str name " witness " witness " did not hit step budget: " (pr-str res)))))
            (finally
              (when ext-ns-obj
                (doseq [k (keys ext-defs)]
                  (ns-unmap ext-ns-obj k))))))))))

(deftest sample-tuples-preserves-full-arity-above-three
  (let [r (java.util.Random. 31399)]
    (doseq [param-types '[[Nat Int Bool (Vec Nat)]
                          [Nat Int Bool (Vec Nat) Any]]]
      (let [tuples (sample-tuples r param-types {})]
        (is (seq tuples))
        (is (every? #(= (count param-types) (count %)) tuples)
            (str "expected width " (count param-types) " for " (pr-str tuples)))))))
