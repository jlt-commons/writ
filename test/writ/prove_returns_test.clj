(ns writ.prove-returns-test
  "An induction hypothesis says its law holds or throws.  Where the goal
  ran every call of the hypothesis, the hypothesis returned, and holds: a
  loop whose step may throw is proved by it.  Beside each law proved so,
  false ones of its shape."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.prove :as prover]
            [writ.prove.check :as check]
            [writ.prove.returns :as returns]
            [writ.prove.returns.check :as returns-check]
            [writ.prove.returns.infer :as infer]
            [writ.prove.returns.types :as ty]
            [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.known :as rw-known]
            [writ.prove.scheme :as sc]
            [writ.prove.term :as term]
            [writ.prove.translate :as tr]))

(def ^:private fns
  "Loops up v from i.  The case of one, with no default, may throw, and so
  may the end of another."
  '[(ns writ.prove-returns-test.fns)
    (defn first-of [v i]
      (if (< i (count v)) (case (nth v i) 0 :zero 1 :one 2 (first-of v (inc i))) :none))
    (defn wrong-of [v i]
      (if (< i (count v)) (case (nth v i) 0 :zero 1 :two 2 (wrong-of v (inc i))) :none))
    (defn to-end [v i]
      (if (< i (count v)) (if (= 0 (nth v i)) 5 (to-end v (inc i))) (nth v i)))
    (defn halted [v i]
      (if (< i (count v)) (if (= 0 (nth v i)) 5 (case (nth v i) 1 (halted v (inc i)))) (nth v i)))
    (defn twice [v i]
      (if (< i (count v))
        (case (count v)
          0 (case i 0 (twice v (inc i)) 1 (twice v (inc i)) 2 1)
          1 (if (twice v (inc i)) (twice v (inc i)) 0)
          2 (first i))
        (nth v 0)))
    (defn dropped-in-test [v i] (if (cons (nth v 0) nil) (pos? (quot 2 i)) true))
    (defn dropped-in-map [v i] (let [m {:a (nth v 0) :b (quot 7 i)}] (:b m)))
    (defn over-dropped [v i] (if (vector (dropped-in-test v i)) (dropped-in-test v i) 3))
    (defn some-in? [v] (if (empty? v) false (if (empty? (rest v)) true (some-in? (rest v)))))
    (defn size [v] (if (empty? v) 7 (if (empty? (rest v)) 1 (size (rest v)))))
    (defn seven-or-one [v] (if (empty? v) 7 1))
    (defn below [v] (if (empty? v) -1 1))])

(def ^:private host
  "The same fns, to run."
  (binding [*ns* (create-ns 'writ.prove-returns-test.fns)]
    (refer 'clojure.core)
    (doseq [form (rest fns)] (eval form))
    *ns*))

(def ^:private known
  (let [[defs own] (prover/definitions [['writ.prove-returns-test.fns fns]])]
    {:defs defs :own own :tenv {} :target 'writ.prove-returns-test.fns :allow-vacuous true
     :rets '{writ.prove-returns-test.fns/some-in? Bool writ.prove-returns-test.fns/size Int
            writ.prove-returns-test.fns/seven-or-one Int writ.prove-returns-test.fns/below Int}}))

(defn- qualified [body]
  (walk/postwalk #(if (and (symbol? %) (ns-resolve host %) (= host (:ns (meta (ns-resolve host %)))))
                    (symbol "writ.prove-returns-test.fns" (name %))
                    %)
                 body))

(defn- closed [bs body]
  (reduce (fn [acc [x t]] (list 'forall [x t] acc)) (qualified body) (reverse (partition 2 bs))))

(defn- prove
  ([bs body] (prove bs body []))
  ([bs body lemmas]
   (prover/prove-law (assoc known :prop (closed bs body)
                            :lemmas (for [[n bs body] lemmas] {:name n :prop (closed bs body)})))))

(defn- law-at
  "Law body's value, or :throws, with its variables bound as at says."
  [body at]
  (let [body (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'if (second %) (nth % 2) true) %)
                            (qualified body))
        vs (vec (keys at))]
    (try (boolean (apply (eval (list 'fn vs body)) (map at vs))) (catch Throwable _ :throws))))

(defn- value-at
  "Law body's value at v and i, or :throws."
  [body at]
  (let [body (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'if (second %) (nth % 2) true) %)
                            (qualified body))]
    (try (boolean (apply (eval (list 'fn '[v i] body)) at)) (catch Throwable _ :throws))))

(def ^:private bs '[v (Vec Int) i Nat])

(deftest a-loop-whose-step-may-throw-is-proved-by-its-hypothesis
  (doseq [body '[(or (= :none (first-of v i)) (= :zero (first-of v i)) (= :one (first-of v i)))
                 (not (= :two (first-of v i)))
                 (not (= :two (first [(first-of v i)])))]]
    (let [r (prove bs body)]
      (is (:proved r) (pr-str body))
      (is (:guarded (:trace r)) (pr-str body)))))

(deftest a-false-law-of-a-loop-that-may-throw-is-refused
  (doseq [[body at] '[[(or (= :none (wrong-of v i)) (= :zero (wrong-of v i)) (= :one (wrong-of v i))) [[2 1] 0]]
                      [(not (= :two (wrong-of v i))) [[1] 0]]
                      [(not (= :one (first-of v i))) [[2 1] 0]]
                      [(= :none (first-of v i)) [[0] 0]]
                      ;; the law throws at i + 1, past v's end, and returns at i
                      [(not (= 5 (to-end v i))) [[0] 0]]
                      [(< (to-end v i) (to-end v i)) [[0] 0]]
                      [(not (= 5 (halted v i))) [[0] 0]]
                      [(< (halted v i) (halted v i)) [[1 0] 0]]
                      [(=> (< i (count v)) (< (nth v i) (nth v i))) [[0] 0]]
                      [(=> (= (nth v 1) (nth v 1)) (not (= 5 (to-end v i)))) [[0 0] 0]]
                      [(not (if (= i 0) true (= 5 (to-end v i)))) [[] 0]]]]
    (is (false? (value-at body at)) (pr-str body at))
    (is (not (:proved (prove bs body))) (pr-str body))))

;; each looks up v's first element, throwing at [], and drops it: what is
;; left when its call is unfolded is a call the goal ran, though at [] the
;; helper did not return
(deftest a-helper-that-drops-a-throw-does-not-count-as-returned
  (doseq [[body at] '[[(dropped-in-test v i) [[1] 3]]
                      [(over-dropped v i) [[1] 3]]
                      [(= 1 (dropped-in-map v i)) [[1] 1]]]]
    (is (false? (value-at body at)) (pr-str body at))
    (is (= :throws (value-at body (assoc at 0 []))) (pr-str body))
    (is (not (:proved (prove bs body))) (pr-str body))))

(deftest the-checker-holds-a-guarded-induction-to-what-returned
  (let [body '(not (= :two (first-of v i)))
        {:keys [trace proved]} (prove bs body)
        opts (assoc known :types '{v (Vec Int) i Nat} :lemmas [])
        g (sc/goal (tr/context (:own known)) '[v i] (qualified body))
        check #(check/check-proof opts g %)]
    (is proved)
    (is (:ok (check trace)) (:reason (check trace)))
    (testing "unguarded, its hypothesis must be shown to return, and a case throws"
      (is (re-find #"does not throw" (str (:reason (check (dissoc trace :guarded)))))))
    (testing "a guarded trace is no way to prove a false law"
      (let [false-body '(not (= :two (wrong-of v i)))
            g (sc/goal (tr/context (:own known)) '[v i] (qualified false-body))]
        (is (not (:ok (check/check-proof opts g trace))))))))

(deftest what-ran-is-what-a-value-needed
  (let [f [:app 'f 'x] g [:app 'g 'x]]
    (is (= #{f} (returns/ran [:if f g [:lit true]])) "a branch may not have run")
    (is (= #{f [:call 'inc f]} (returns/ran [:call 'inc f])))
    (is (= #{} (returns/ran [:sq [:econs f [:enil]]])) "nor an element of a lazy sequence")
    (is (= #{f g} (returns/ran [:le [:lin 1 [[f 1] [g -1]]]])))))

(deftest a-term-returns-by-what-ran-and-what-never-throws
  (let [ctx (rw/context {:types '{x Any v (Vec Int) n Nat}
                         :defs '{opened {:params [y] :body [:call first [:app f y]] :recursive? false}
                                 looped {:params [y] :body [:app looped y] :recursive? true}}})
        f [:app 'f 'x]
        returned? (fn [t & calls] (returns/returns? ctx (set calls) t))]
    (testing "a call that did not run may throw, wherever it stands"
      (is (not (returned? f)))
      (is (not (returned? [:call 'not f])))
      (is (not (returned? [:sq [:econs f [:enil]]])))
      (is (not (returned? [:call 'writ.prove.term/strict f [:lit 1]])))
      (is (not (returned? [:if 'x f [:lit true]]))))
    (testing "one that ran did not"
      (is (returned? f f))
      (is (returned? [:call '= f [:lit 1]] f))
      (is (not (returned? [:call 'first f] f)))
      (is (not (returned? [:call '= f f] f)) "= may read a lazy sequence on, to a throw"))
    (testing "a call is read through its definition, but not a recursive one"
      (is (returned? [:app 'opened 'x] f [:call 'first f]))
      (is (not (returned? [:app 'opened 'x] f)))
      (is (not (returned? [:app 'looped 'x]))))
    (testing "a fn literal counts as run only as it stands: normalised, it may drop a throw"
      (let [sum (fn [body] [:call 'reduce [:fn '[a x] body] [:lit 0] 'v])
            drops [:call 'second [:sq [:econs [:call 'nth 'v 'n] [:econs [:lit 1] [:enil]]] :vector]]
            ran (rw/normalize ctx (sum [:lit 1]))]
        (is (= ran (rw/normalize ctx (sum drops))) "the two have one normal form")
        (is (returned? (sum [:lit 1]) ran))
        (is (not (returned? (sum drops) ran)))))
    (testing "a core fn called with too many arguments throws"
      (is (not (returned? [:call 'not 'n 'n])))
      (is (not (returned? [:call 'inc 'n 'n])))
      (is (returned? [:call 'inc 'n])))
    (testing "a core fn at arguments it takes"
      (is (returned? [:call 'first 'v]))
      (is (not (returned? [:call 'first 'x])))
      (is (returned? [:call '< 'n [:call 'count 'v]]))
      (is (not (returned? [:call '< 'n 'x])))
      (is (not (returned? [:call 'nth 'v 'n])))
      (is (not (returned? [:bottom]))))))

;; At v [] the hypothesis of each law throws, and the law says nothing.  Read
;; as true there, it gives the conclusion at [_], where the law is false.
(deftest a-hypothesis-of-the-law-that-throws-gives-no-induction-hypothesis
  (doseq [[bs body at] '[[[ov (List Int) ss (Vec Int)] (=> (cons (nth ss 0) ov) (seq ov)) {ov () ss [1]}]
                         [[ov (List Int) ss (Vec Int)] (=> (vector (nth ss 0)) (seq ov)) {ov () ss [1]}]
                         [[ov (List Int) ss (Vec Int)] (=> (= (nth ss 0) (nth ss 0)) (seq ov)) {ov () ss [1]}]]]
    (is (not (law-at body at)) (pr-str body))
    (is (not (:proved (prove bs body))) (pr-str body))))

;; Each lemma holds or throws, and throws at [] alone, where the law it is
;; used for is false.
(deftest a-lemma-that-throws-somewhere-says-nothing-there
  (doseq [[lemma body] '[[(=> (cons (nth v 0) v) (some-in? v)) (some-in? v)]
                         [(=> (vector (nth v 0)) (some-in? v)) (some-in? v)]
                         [(=> (vector (nth v 0)) (= 1 (size v))) (= 1 (size v))]
                         [(= (seven-or-one v) (if (nth v 0) 1 1)) (= 1 (seven-or-one v))]
                         [(= (seven-or-one v) (if (= 3 (nth v 0)) 1 1)) (= 1 (seven-or-one v))]
                         [(= (seven-or-one v) (+ 1 (* 0 (nth v 0)))) (= 1 (seven-or-one v))]
                         ;; read by the arithmetic
                         [(=> (vector (nth v 0)) (<= 0 (below v))) (<= 0 (below v))]
                         [(=> (vector (nth v 0)) (<= 0 (below v))) (<= 0 (+ (below v) (below v)))]
                         [(=> (vector (nth v 0)) (<= 0 (below v))) (< -1 (below v))]]
          :let [bs '[v (Vec Int)] r (prove bs lemma)]]
    (is (:proved r) (str "the lemma " (pr-str lemma)))
    (is (law-at lemma '{v [3]}))
    (is (not (law-at body '{v []})) (pr-str body))
    (is (not (:proved (prove bs body [['l bs lemma]]))) (pr-str lemma body))))

(deftest a-lemma-that-returns-is-used
  (doseq [[lemma body] '[[(=> (pos? (count v)) (some-in? v)) (=> (< 0 (count v)) (some-in? v))]
                         [(=> (pos? (count v)) (= 1 (size v))) (=> (< 0 (count v)) (= 2 (+ 1 (size v))))]
                         ;; it throws only where the law does too
                         [(=> (vector (nth v 0)) (some-in? v)) (=> (integer? (nth v 0)) (some-in? v))]]
          :let [bs '[v (Vec Int)]]]
    (is (:proved (prove bs lemma)) (pr-str lemma))
    (is (:proved (prove bs body [['l bs lemma]])) (pr-str lemma body))))

(deftest a-loop-that-calls-itself-twice-is-given-up-on
  ;; under :total its formula, written out, doubled with each step of the
  ;; loop, and the solver ran out of memory reading it
  (let [body '(not (= (twice v i) 1))]
    (is (false? (value-at body [[1] 0])))
    (is (not (:proved (prove bs body))))))

;; Split on a test the goal does not run, each case proved by the lemma: at
;; [] the test throws, and neither case holds.
(deftest the-checker-refuses-a-split-on-a-test-that-may-throw
  (let [body '(= 1 (size v))
        rules (sc/lemma-rules {:name 'l :prop (closed '[v (Vec Int)] '(=> (vector (nth v 0)) (= 1 (size v))))}
                              (:defs known) {} (:own known))
        opts (assoc known :types '{v (Vec Int)} :lemmas rules)
        g (sc/goal (tr/context (:own known)) '[v] (qualified body))
        c (rw/normalize (rw/context opts) '[:call <= [:lit 3] [:call nth v [:lit 0]]])]
    (is (false? (law-at body '{v []})))
    (is (not (:ok (check/check-proof opts g {:by :cases :proofs [{:by :split :on c :then {:by :rewriting} :else {:by :rewriting}}]}))))))

(def ^:private core-fn-types
  (merge
    '{x Any n Nat i Int s String sym Symbol
      v (Vec Int) xs (List Int) ks (Vec Keyword)
      st (Set Nat)
      m (Map Keyword Nat)
      ma (Map Any Int)
      mm (Map Keyword (Maybe Int))
      nested (Map Keyword (Map Keyword Nat))
      rec {:a Nat}
      rec2 {:a {:b Nat}}
      tup (Tuple Nat Keyword)
      tups (Vec (Tuple Int Int))}
    {'sq (list ::ty/Seq 'Int)}))

(def ^:private core-fn-locals (vec (keys core-fn-types)))

(defn- make-core-fn-env []
  (let [ctx (rw/context {:types core-fn-types :tenv {} :return-cache (atom [])})
        lower (fn [form] (tr/lower-term (tr/context {}) core-fn-locals form))]
    {:ctx ctx
     :lower lower
     :ok? (fn [form] (returns-check/goal-returns? ctx #{} (lower form)))
     :ty-of (fn [form] (infer/type-of ctx (lower form)))}))

(deftest numeric-bounds-for-bit-shifts-repeat-drop-and-nth
  (let [{:keys [ok?]} (make-core-fn-env)]
    (testing "bit-shift-left and bit-shift-right require 64-bit bounded integers"
      (is (ok? '(bit-shift-left 1 3)))
      (is (ok? '(bit-shift-left 1 (min n 10))))
      (is (ok? '(bit-shift-right (count [1 2 3]) 1)))
      (is (ok? '(bit-shift-left 1 (count (range 10)))))
      (is (ok? '(if (<= (count v) 100) (bit-shift-right (count v) 1) 0)))
      (is (ok? '(if (and (<= 0 i) (< i 64)) (bit-shift-left 1 i) 0)))
      (is (ok? '(bit-shift-left 1 (count (repeat -9223372036854775808N 0)))))
      (is (ok? '(bit-shift-left 1 (min (count (repeat 9223372036854775807N 0)) 10))))
      (is (not (ok? '(bit-shift-left 1 (count (range 9223372036854775808N))))) "unbounded range count exceeds Long/MAX_VALUE")
      (is (not (ok? '(bit-shift-right 1 (count (range 9223372036854775808N))))) "unbounded range count exceeds Long/MAX_VALUE")
      (is (not (ok? '(bit-shift-left (count (range 9223372036854775808N)) 1))) "unbounded range count as left operand")
      (is (not (ok? '(bit-shift-right (count (range 9223372036854775808N)) 1))) "unbounded range count as left operand")
      (is (not (ok? '(bit-shift-left 1 (count (repeat -9223372036854775809N 0))))) "repeat underflows signed Long")
      (is (not (ok? '(bit-shift-right 1 (count (repeat -9223372036854775809N 0))))) "repeat underflows signed Long")
      (is (not (ok? '(bit-shift-left (count (repeat -9223372036854775809N 0)) 1))) "repeat underflow as left operand")
      (is (not (ok? '(bit-shift-right (count (repeat -9223372036854775809N 0)) 1))) "repeat underflow as left operand")
      (is (not (ok? '(bit-shift-left 1 (min (count (repeat 9223372036854775808N 0)) 10)))) "repeat overflows signed Long under min")
      (is (not (ok? '(bit-shift-right 1 (min (count (repeat 9223372036854775808N 0)) 10)))) "repeat overflows signed Long under min")
      (is (not (ok? '(bit-shift-left (min (count (repeat 9223372036854775808N 0)) 10) 1))) "repeat overflow under min as left operand")
      (is (not (ok? '(bit-shift-right (min (count (repeat 9223372036854775808N 0)) 10) 1))) "repeat overflow under min as left operand")
      (is (not (ok? '(bit-shift-left 1 (count (drop 9223372036854775808N [1 2 3]))))) "drop overflows 32-bit int on IDrop")
      (is (not (ok? '(bit-shift-right (count (drop 2147483648 [1 2 3])) 1))) "drop overflows 32-bit int as left operand")
      (is (not (ok? '(bit-shift-left 1 (nth [1 2] 9223372036854775808N 0)))) "3-arg nth overflows 32-bit int")
      (is (not (ok? '(bit-shift-right (nth (range 9223372036854775808N) 2147483648) 1))) "2-arg nth on large range overflows 32-bit int")
      (is (not (ok? '(bit-shift-left 1 (count sq)))) "unbounded sequence count may be a BigInt range")
      (is (not (ok? '(bit-shift-right (count sq) 1))) "unbounded sequence count may be a BigInt range")
      (is (not (ok? '(bit-shift-left 1 (count v)))) "vector count is conservatively rejected without an explicit <= Long/MAX_VALUE bound")
      (is (not (ok? '(bit-shift-right (count v) 1))) "vector count is conservatively rejected without an explicit <= Long/MAX_VALUE bound")
      (is (not (ok? '(bit-shift-left n 2))) "unbounded Nat may be a BigInt")
      (is (not (ok? '(bit-shift-right 1 n))) "unbounded shift may be a BigInt")
      (is (not (ok? '(bit-shift-left s 1))))
      (is (not (ok? '(bit-shift-left 1)))))
    (testing "repeat requires 64-bit signed Long count"
      (is (ok? '(repeat 0 1)))
      (is (ok? '(repeat -9223372036854775808N 0)))
      (is (ok? '(repeat 9223372036854775807N 0)))
      (is (ok? '(repeat (min n 10) 0)))
      (is (ok? '(if (and (<= -10 i) (<= i 10)) (repeat i 0) [])))
      (is (not (ok? '(repeat -9223372036854775809N 0))))
      (is (not (ok? '(repeat 9223372036854775808N 0))))
      (is (not (ok? '(repeat n 0))))
      (is (not (ok? '(repeat i 0))))
      (is (not (ok? '(repeat 0)))))
    (testing "drop requires 32-bit upper-bounded count in 2-arg form"
      (is (ok? '(drop 2147483647 v)))
      (is (ok? '(drop -9223372036854775809N v)))
      (is (ok? '(drop (min n 10) v)))
      (is (ok? '(into (vec v) (drop 9223372036854775808N) v)))
      (is (ok? '(take 9223372036854775808N v)))
      (is (not (ok? '(drop 2147483648 v))))
      (is (not (ok? '(drop 9223372036854775808N v))))
      (is (not (ok? '(drop n v)))))
    (testing "nth rejects out-of-range 32-bit indices"
      (is (ok? '(nth [1 2] 0 0)))
      (is (ok? '(nth [1 2] -2147483648 0)))
      (is (ok? '(nth [1 2] 2147483647 0)))
      (is (ok? '(nth nil 0)))
      (is (ok? '(if (< n (count v)) (nth v n) 0)))
      (is (ok? '(if (and (< n (count xs)) (<= n 100)) (nth xs n) 0)))
      (is (ok? '(if (and (< n (count sq)) (<= n 100)) (nth sq n) 0)))
      (is (ok? '(if (< n (count [1 2])) (nth [1 2] n) 0)))
      (is (not (ok? '(if (< n (count xs)) (nth xs n) 0))) "List may be a range exceeding Integer/MAX_VALUE")
      (is (not (ok? '(if (< n (count sq)) (nth sq n) 0))) "Seq may be a range exceeding Integer/MAX_VALUE")
      (is (not (ok? '(nth [1 2] 2147483648 0))))
      (is (not (ok? '(nth [1 2] -2147483649 0))))
      (is (not (ok? '(nth [1 2] 9223372036854775808N 0))))
      (is (not (ok? '(nth [1 2] -9223372036854775809N 0))))
      (is (not (ok? '(nth nil 2147483648))))
      (is (not (ok? '(nth (range 9223372036854775808N) 2147483648)))))))

(deftest higher-order-comp-complement-keyword-and-hash-set-callbacks
  (let [{:keys [ok?]} (make-core-fn-env)]
    (testing "comp, complement, and keyword-as-fn"
      (is (ok? '(comp)))
      (is (ok? '(comp inc dec)))
      (is (ok? '(complement pos?)))
      (is (ok? '(map (comp inc inc) v)))
      (is (ok? '(filterv (complement pos?) v)))
      (is (ok? '(let [f (comp str inc)] (f n))))
      (is (ok? '(let [f (complement pos?)] (f n))))
      (is (ok? '(map :a [{:a 1}])))
      (is (ok? '(let [f :a] (f {:a 1}))))
      (is (not (ok? '(map (comp inc str) v))))
      (is (not (ok? '(map (comp 1 inc) v))))
      (is (not (ok? '(filterv (complement pos?) ks))))
      (is (not (ok? '(let [f (comp 1)] (f n)))))
      (is (not (ok? '(let [f (complement 1)] (f n)))))
      (is (not (ok? '(let [f (comp)] (f n n)))))
      (is (not (ok? '(complement))))
      (is (not (ok? '(map :a [m]))) "bare Map may be a sorted-map with incompatible comparator")
      (is (not (ok? '(let [f :a] (f m)))))
      (is (not (ok? '(let [f :a] (f st)))))
      (is (not (ok? '(let [f :a] (f rec)))))
      (is (not (ok? '(let [f :a] (f x))))))
    (testing "hash-set and map callbacks require equality-safe keys and elements"
      (is (ok? '(some (hash-set 1 2) v)))
      (is (ok? '(let [f (hash-set {:a 1})] (f {:b 2}))))
      (is (not (ok? '(some (hash-set {:a 1}) [m]))) "set-as-fn lookup with bare Map key may throw on =")
      (is (not (ok? '(let [f (hash-set {:a 1})] (f m)))) "applied hash-set lookup with bare Map key may throw on =")
      (is (not (ok? '(map-indexed (fn [i k] (get (array-map {:a 1} 0) k)) [m])))
          "callback lookup on array-map with bare Map key may throw on ="))))

(deftest map-and-set-lookups-require-comparator-free-eq-safe-targets
  (let [{:keys [ok?]} (make-core-fn-env)]
    (testing "get and direct keyword invocation require comparator-free targets and eq-safe map/set keys"
      (is (ok? '(get {:a 1} :a)))
      (is (ok? '(get {:a 1} :b 0)))
      (is (ok? '(get (hash-map :a 1) :a)))
      (is (ok? '(get #{1 2} 1)))
      (is (ok? '(get (hash-set 1 2) 1)))
      (is (ok? '(get v 0)))
      (is (ok? '(get s 0)))
      (is (ok? '(get nil :a)))
      (is (ok? '(get n :a)))
      (is (ok? '(get [1 2] m)) "vector get ignores non-integer keys without invoking =")
      (is (ok? '(get s m)) "string get ignores non-integer keys without invoking =")
      (is (ok? '(get nil m)) "nil get never invokes =")
      (is (ok? '(get n m)) "scalar get never invokes =")
      (is (ok? '(get tup m)) "tuple get never invokes =")
      (is (ok? '(map-indexed (fn [i x] (:a x)) [{:a 1}])))
      (is (ok? '(map-indexed (fn [i x] (:a x)) [(hash-map :a 1)])))
      (is (not (ok? '(get (array-map {:a 1} 0) m))) "lookup key may be a sorted-map throwing on =")
      (is (not (ok? '(get (hash-map {:a 1} 0) m))) "hash-map lookup key may collide and throw on =")
      (is (not (ok? '(get (hash-set {:a 1}) m))) "hash-set lookup key may collide and throw on =")
      (is (not (ok? '(get m :a))) "bare Map may be a sorted-map")
      (is (not (ok? '(get m :a 0))) "bare Map may be a sorted-map")
      (is (not (ok? '(get st 1))) "bare Set may be a sorted-set")
      (is (not (ok? '(get rec :a))) "record param may be a sorted-map")
      (is (not (ok? '(get x :a))) "Any may be a sorted-map or sorted-set")
      (is (not (ok? '(map-indexed (fn [i m] (:a m)) [m]))) "direct keyword call lowers to get")
      (is (not (ok? '(map-indexed (fn [i s] (:a s)) [st]))) "direct keyword call on bare Set")
      (is (not (ok? '(map-indexed (fn [i r] (:a r)) [rec]))) "direct keyword call on record param")
      (is (not (ok? '(map-indexed (fn [i y] (:a y)) [x]))) "direct keyword call on Any"))
    (testing "contains? requires an unsorted mapping or unsorted set with eq-safe keys"
      (is (ok? '(contains? {:a 1} :a)))
      (is (ok? '(contains? (hash-map :a 1) :a)))
      (is (ok? '(contains? #{1 2} 1)))
      (is (ok? '(contains? (hash-set 1 2) 1)))
      (is (ok? '(contains? (zipmap ks v) :a)))
      (is (ok? '(contains? nil :a)))
      (is (not (ok? '(contains? (hash-map {:a 1} 0) m))) "bare Map key may throw on =")
      (is (not (ok? '(contains? (hash-set {:a 1}) m))) "bare Map element may throw on =")
      (is (not (ok? '(contains? m :a))) "bare Map may be a sorted-map")
      (is (not (ok? '(contains? st 1))) "bare Set may be a sorted-set")
      (is (not (ok? '(contains? rec :a))) "record param may be a sorted-map")
      (is (not (ok? '(contains? x :a))))
      (is (not (ok? '(contains? v 0)))))
    (testing "get-in requires comparator-free containers and eq-safe keys along non-empty paths"
      (is (ok? '(get-in {:a {:b 1}} [:a :b])))
      (is (ok? '(get-in (hash-map :a 1) [:a :b] 0)))
      (is (ok? '(get-in (zipmap ks v) [:a])))
      (is (ok? '(get-in {:a 1} s)))
      (is (ok? '(get-in {:a m} [:a])) "only outer unsorted map is looked up")
      (is (ok? '(get-in [m] [0])) "only outer vector is looked up")
      (is (ok? '(get-in "abc" [0 :a])))
      (is (ok? '(get-in n [:a :b])))
      (is (ok? '(get-in m [])))
      (is (ok? '(get-in m nil)))
      (is (ok? '(get-in st [])))
      (is (ok? '(get-in x nil)))
      (is (ok? '(get-in x [])))
      (is (ok? '(if (zero? (count ks)) (get-in m ks) nil)))
      (is (ok? '(if (<= (count ks) 1) (get-in {:a m} ks) nil)))
      (is (not (ok? '(get-in (hash-map {:a 1} 0) [m]))) "path key may be a sorted-map throwing on =")
      (is (not (ok? '(get-in {:a (hash-map {:b 1} 0)} [:a m]))) "nested path key may throw on =")
      (is (not (ok? '(get-in m [:a]))) "bare Map may be a sorted-map")
      (is (not (ok? '(get-in m [:a :b]))))
      (is (not (ok? '(get-in m s))))
      (is (not (ok? '(get-in st [:a]))) "bare Set may be a sorted-set")
      (is (not (ok? '(get-in rec [:a]))) "record param may be a sorted-map")
      (is (not (ok? '(get-in x [:a] 0))) "Any may be a sorted-map or sorted-set")
      (is (not (ok? '(get-in {:a m} [:a :b]))) "inner bare Map may be a sorted-map")
      (is (not (ok? '(get-in [m] [0 :a]))) "inner bare Map may be a sorted-map")
      (is (not (ok? '(get-in {:a m} ks))) "unknown path depth reaches inner bare Map")
      (is (not (ok? '(get-in m n))))
      (is (not (ok? '(get-in m x)))))))

(deftest map-and-set-updates-require-unsorted-eq-safe-collections
  (let [{:keys [ctx lower ok? ty-of]} (make-core-fn-env)]
    (testing "assoc, dissoc, and merge require unsorted mappings with eq-safe keys"
      (is (ok? '(assoc {} :a 1)))
      (is (ok? '(assoc {:a 1} :b 2)))
      (is (ok? '(assoc (hash-map :a 1) :b 2 :c 3)))
      (is (ok? '(assoc (zipmap ks v) :a 1)))
      (is (ok? '(assoc nil :a 1)))
      (is (ok? '(assoc (if x {:a 1} nil) :b 2)))
      (is (ok? '(map-indexed (fn [i m] (assoc m :a 1)) [{}])))
      (is (ok? '(map-indexed (fn [i m] (assoc m :a 1)) [{:b 2}])))
      (is (not (ok? '(assoc (hash-map {:a 1} 0) m 1))) "bare Map key may throw on =")
      (is (not (ok? '(assoc ma :a 1))) "bare Map may be a sorted-map")
      (is (not (ok? '(assoc m :a 1))) "bare Map may be a sorted-map")
      (is (not (ok? '(assoc rec :a 1))) "record param may be a sorted-map")
      (is (not (ok? '(assoc x :a 1))))
      (is (not (ok? '(assoc v 0 1))))
      (is (not (ok? '(assoc {:a 1}))))
      (is (not (ok? '(assoc {:a 1} :b))))
      (is (not (ok? '(map-indexed (fn [i m] (assoc m :a 1)) [ma]))) "callback assoc on bare Map")
      (is (not (ok? '(map-indexed (fn [i m] (assoc m :a 1)) [m]))) "callback assoc on bare Map")
      (is (ok? '(dissoc {} :a)))
      (is (ok? '(dissoc {:a 1} :a)))
      (is (ok? '(dissoc (hash-map :a 1) :a :b)))
      (is (ok? '(dissoc (zipmap ks v) :a)))
      (is (ok? '(dissoc nil :a)))
      (is (ok? '(dissoc (if x {:a 1} nil) :a)))
      (is (ok? '(dissoc ma)) "1-arg dissoc returns its argument without invoking comparator")
      (is (ok? '(dissoc m)))
      (is (ok? '(dissoc n)))
      (is (ok? '(map-indexed (fn [i m] (dissoc m :a)) [{}])))
      (is (ok? '(map-indexed (fn [i m] (dissoc m :a)) [{:a 1}])))
      (is (not (ok? '(dissoc (hash-map {:a 1} 0) m))) "bare Map key may throw on =")
      (is (not (ok? '(dissoc ma :a))) "bare Map may be a sorted-map")
      (is (not (ok? '(dissoc m :a))) "bare Map may be a sorted-map")
      (is (not (ok? '(dissoc rec :a))) "record param may be a sorted-map")
      (is (not (ok? '(dissoc x :a))))
      (is (not (ok? '(dissoc v 0))))
      (is (not (ok? '(dissoc))))
      (is (not (ok? '(map-indexed (fn [i m] (dissoc m :a)) [ma]))) "callback dissoc on bare Map")
      (is (not (ok? '(map-indexed (fn [i m] (dissoc m :a)) [m]))) "callback dissoc on bare Map")
      (is (ok? '(merge)))
      (is (ok? '(merge ma)) "1-arg merge returns its argument without invoking comparator")
      (is (ok? '(merge m)))
      (is (ok? '(merge n)))
      (is (ok? '(merge {} {:a 1})))
      (is (ok? '(merge {:a 1} {:b 2})))
      (is (ok? '(merge (hash-map :a 1) (hash-map :b 2))))
      (is (ok? '(merge nil {:a 1})))
      (is (ok? '(merge {:a 1} nil {:b 2})))
      (is (ok? '(merge (if x {:a 1} nil) {:b 2})))
      (is (ok? '(map-indexed (fn [i m] (merge m {:a 1})) [{}])))
      (is (ok? '(map-indexed (fn [i m] (merge m {:a 1})) [{:b 2}])))
      (is (not (ok? '(merge (hash-map {:a 1} 0) (hash-map m 1)))) "merged map key may throw on =")
      (is (not (ok? '(merge ma {:a 1}))) "bare Map may be a sorted-map")
      (is (not (ok? '(merge m {:a 1}))) "bare Map may be a sorted-map")
      (is (not (ok? '(merge {:a 1} ma))) "all merge args >= 2 must be unsorted mappings")
      (is (not (ok? '(merge nil ma {:a 1}))) "leading nil before bare Map is rejected")
      (is (not (ok? '(merge rec {:a 1}))) "record param may be a sorted-map")
      (is (not (ok? '(merge x {:a 1}))))
      (is (not (ok? '(merge {:a 1} v))))
      (is (not (ok? '(map-indexed (fn [i m] (merge m {:a 1})) [ma]))) "callback merge on bare Map")
      (is (not (ok? '(map-indexed (fn [i m] (merge m {:a 1})) [m]))) "callback merge on bare Map"))
    (testing "conj and disj require eq-safe unsorted sets"
      (is (ok? '(conj v 1)))
      (is (ok? '(conj xs 1)))
      (is (ok? '(conj sq 1)))
      (is (ok? '(conj nil 1)))
      (is (ok? '(conj #{1 2} 3)))
      (is (ok? '(conj (hash-set 1 2) 3)))
      (is (ok? '(conj (set v) 1)))
      (is (not (ok? '(conj (hash-set {:a 1}) m))) "bare Map element may throw on =")
      (is (not (ok? '(conj st 1))) "bare Set may be a sorted-set")
      (is (not (ok? '(conj (set st) 1))) "(set sorted-set) returns the sorted-set unchanged")
      (is (not (ok? '(conj m [:a 1]))))
      (is (not (ok? '(conj x 1))))
      (is (ok? '(disj #{1 2} 1)))
      (is (ok? '(disj (hash-set 1 2) 1 2)))
      (is (ok? '(disj (set v) 1)))
      (is (ok? '(disj (set m) [:a 1])))
      (is (ok? '(disj (if x #{1} nil) 1)))
      (is (ok? '(disj nil 1)))
      (is (ok? '(disj n)))
      (is (ok? '(disj st)) "1-arg disj returns its argument without invoking comparator")
      (is (not (ok? '(disj (hash-set {:a 1}) m))) "bare Map element may throw on =")
      (is (not (ok? '(disj st 1))) "bare Set may be a sorted-set")
      (is (not (ok? '(disj (set st) 1))) "(set sorted-set) returns the sorted-set unchanged")
      (is (not (ok? '(disj st 1 2))) "bare Set may be a sorted-set")
      (is (not (ok? '(disj v 1))))
      (is (not (ok? '(disj m :a))))
      (is (not (ok? '(disj n 1))))
      (is (not (ok? '(disj)))))
    (testing "assoc-in, update, and update-in require unsorted mappings with eq-safe keys"
      (is (ok? '(assoc-in {:a 1} [:a] 2)))
      (is (ok? '(assoc-in (hash-map :a (hash-map :b 1)) [:a :b] 2)))
      (is (ok? '(assoc-in (zipmap ks v) [:a] 1)))
      (is (ok? '(assoc-in {} ks 1)))
      (is (ok? '(assoc-in nil ks 1)))
      (is (ok? '(assoc-in {:a 1} [] 1)))
      (is (ok? '(assoc-in {:a m} [:a] 1)) "replaces outer unsorted map entry without touching inner Map")
      (is (ok? '(if (<= (count ks) 1) (assoc-in {:a 1} ks 2) {})))
      (is (not (ok? '(assoc-in (hash-map {:a 1} 0) [m] 1))) "path key may throw on =")
      (is (not (ok? '(assoc-in m [:a] 1))) "bare Map may be a sorted-map")
      (is (not (ok? '(assoc-in m [] 1))) "empty path calls (assoc m nil 1), invoking comparator")
      (is (not (ok? '(assoc-in nested [:a :b] 1))) "bare nested Map may be a sorted-map")
      (is (not (ok? '(assoc-in rec [:a] 1))) "record param may be a sorted-map")
      (is (not (ok? '(assoc-in {:a m} [:a :b] 1))) "inner bare Map may be a sorted-map")
      (is (not (ok? '(assoc-in {:a rec} [:a :b] 1))) "inner record param may be a sorted-map")
      (is (not (ok? '(assoc-in {:a 1} [:a :b] 1))) "nested value is Nat, not a map")
      (is (not (ok? '(assoc-in {:a 1} ks 1))) "unknown path length on non-empty map")
      (is (not (ok? '(assoc-in v [0] 1))))
      (is (not (ok? '(assoc-in {:a 1} n 1))))
      (is (not (ok? '(assoc-in n [:a] 1))))
      (is (ok? '(update {:a 1} :a inc)))
      (is (ok? '(update (hash-map :a 1) :a (fn [y] (if y (inc y) 0)))))
      (is (ok? '(update (zipmap ks v) :a (fn [y] (if y (inc y) 0)))))
      (is (ok? '(update nil :a nil?)))
      (is (ok? '(update {:a 1} :a + 1 2)))
      (is (not (ok? '(update (hash-map {:a 1} 0) m identity))) "bare Map key may throw on =")
      (is (not (ok? '(update m :a (fn [y] (if y (inc y) 0))))) "bare Map may be a sorted-map")
      (is (not (ok? '(update rec :a inc))) "record param may be a sorted-map")
      (is (not (ok? '(update {:a 1} :b inc))) "missing key yields nil")
      (is (not (ok? '(update v 0 inc))))
      (is (not (ok? '(update n :a identity))))
      (is (not (ok? '(update {:a 1} :a 1))))
      (is (ok? '(update-in {:a {:b 1}} [:a :b] inc)))
      (is (ok? '(update-in (hash-map :a (hash-map :b 1)) [:a :b] (fn [y] (if y (inc y) 0)))))
      (is (ok? '(update-in nil ks nil?)))
      (is (ok? '(update-in {} ks nil?)))
      (is (ok? '(update-in {:a {:b 1}} [:a :b] + 2)))
      (is (ok? '(update-in {:a 1} [] nil?)))
      (is (not (ok? '(update-in (hash-map {:a 1} 0) [m] identity))) "path key may throw on =")
      (is (not (ok? '(update-in rec2 [:a :b] inc))) "record param may be a sorted-map")
      (is (not (ok? '(update-in nested [:a :b] (fn [y] (if y (inc y) 0))))) "bare Map may be a sorted-map")
      (is (not (ok? '(update-in m [:a] (fn [y] (if y (inc y) 0))))))
      (is (not (ok? '(update-in m [] identity))) "empty path calls (assoc m nil ...), invoking comparator")
      (is (not (ok? '(update-in {:a m} [:a :b] (fn [y] (if y (inc y) 0))))) "inner bare Map may be a sorted-map")
      (is (not (ok? '(update-in {:a 1} [:a :b] identity))) "nested value is Nat, not a map")
      (is (not (ok? '(update-in {:a {:b 1}} [:a :c] inc))) "missing inner key yields nil")
      (is (not (ok? '(update-in {:a 1} ks identity))))
      (is (not (ok? '(update-in {:a 1} n identity))))
      (is (not (ok? '(update-in v [0] inc)))))
    (testing "into requires sequence, unsorted set, or unsorted mapping target with eq-safe keys/elements"
      (is (ok? '(into)))
      (is (ok? '(into n)))
      (is (ok? '(into (list) v)))
      (is (ok? '(into [] v)))
      (is (ok? '(into [] m)))
      (is (ok? '(into [] st)))
      (is (ok? '(into [] s)))
      (is (ok? '(into [] tup)))
      (is (ok? '(into [] nil)))
      (is (ok? '(into (vec v) m)))
      (is (ok? '(into (vec v) st)))
      (is (= (list 'Vec (list ::ty/Entry 'Keyword 'Nat)) (ty-of '(into [] m))))
      (is (= '(Vec Nat) (ty-of '(into [] st))))
      (is (not (ok? '(into [] n))) "integer is not readable by :elems")
      (is (not (ok? '(into [] x))) "Any is not readable by :elems")
      (is (not= [:call 'nth 'm [:lit 0]] (rw/normalize ctx (lower '(nth (into [] m) 0))))
          "nth-rule must not drop [:elems m] on maps")
      (is (not= [:call 'nth 'm [:lit 0]] (rw/normalize ctx (lower '(nth (vec m) 0))))
          "nth-rule must not drop [:elems m] on maps")
      (is (not= [:call 'nth 'st [:lit 0]] (rw/normalize ctx (lower '(nth (into [] st) 0))))
          "nth-rule must not drop [:elems st] on sets")
      (is (ok? '(into #{} v)))
      (is (ok? '(into (hash-set) v)))
      (is (ok? '(into (set v) v)))
      (is (ok? '(into {} m)))
      (is (ok? '(into (hash-map) m)))
      (is (ok? '(into (zipmap ks v) m)))
      (is (ok? '(into {} (filter (comp pos? val) m))))
      (is (ok? '(into {} [[:a 1]])))
      (is (ok? '(into (vec v) (map inc) v)))
      (is (ok? '(into #{} (map inc) v)))
      (is (ok? '(into {} (filter (comp pos? val)) m)))
      (is (ok? '(into (vec v) (comp (filter pos?) (map inc)) v)))
      (is (ok? '(into [] (distinct) v)))
      (is (not (ok? '(into (hash-map {:a 1} 0) [[m 1]]))) "pair key may throw on =")
      (is (not (ok? '(into (hash-set {:a 1}) [m]))) "element may throw on =")
      (is (not (ok? '(into [] (distinct) [{:a 1} m]))) "distinct transducer hashes elements")
      (is (not (ok? '(into {} ma))) "Map Any Int keys may throw on =")
      (is (not (ok? '(into st v))) "bare Set may be a sorted-set")
      (is (not (ok? '(into (set st) v))) "(set sorted-set) returns the sorted-set unchanged")
      (is (not (ok? '(into st (map inc) v))) "bare Set may be a sorted-set")
      (is (not (ok? '(into m m))) "bare Map may be a sorted-map")
      (is (not (ok? '(into m (filter (comp pos? val)) m))) "bare Map may be a sorted-map")
      (is (not (ok? '(into rec [[:a 1]]))) "record param may be a sorted-map")
      (is (not (ok? '(into {} v))))
      (is (not (ok? '(into {} tups))) "Tuple allows lists, which map conj rejects")
      (is (not (ok? '(into {} [(list :a 1)]))))
      (is (not (ok? '(into {} [[:a 1 2]]))))
      (is (not (ok? '(into n v))))
      (is (not (ok? '(into (list) n))))
      (is (not (ok? '(into (vec v) (map inc) ks))))
      (is (not (ok? '(into (vec v) (take s) v))))
      (is (not (ok? '(into (vec v) 5 v))))
      (is (not (ok? '(into {} (map inc) v)))))
    (testing "merge-with requires all unsorted mappings with eq-safe keys for arity >= 3"
      (is (ok? '(merge-with +)))
      (is (ok? '(merge-with + m)))
      (is (ok? '(merge-with + {:a 1} {:a 2})))
      (is (ok? '(merge-with = {:a 1} {:a m})) "scalar-vs-sorted-map equality never invokes comparators")
      (is (ok? '(merge-with = {:a {1 2}} {:a {3 4}})) "eq-safe unsorted maps compare safely")
      (is (ok? '(merge-with not= {:a 1} {:a 2})))
      (is (ok? '(merge-with + (hash-map :a 1) (hash-map :b 2))))
      (is (ok? '(merge-with + {} {:a 1})))
      (is (ok? '(merge-with 0 {} {:a 1})))
      (is (ok? '(merge-with 0 nil {:a 1})))
      (is (ok? '(merge-with + nil {:a 1})))
      (is (not (ok? '(merge-with))))
      (is (not (ok? '(merge-with = {:a {1 2}} {:a m}))) "map equality against bare Map may invoke sorted-map comparator")
      (is (not (ok? '(merge-with not= {:a {1 2}} {:a m}))) "not= against bare Map may invoke sorted-map comparator")
      (is (not (ok? '(merge-with (fn [a b] (writ.prove.term/same a b)) {:a {1 2}} {:a m}))) "same against bare Map may invoke sorted-map comparator")
      (is (not (ok? '(merge-with + (hash-map {:a 1} 0) (hash-map m 1)))) "merged map key may throw on =")
      (is (not (ok? '(merge-with 0 {} ma))) "sorted Map Any Int may collide hash-equal distinct keys")
      (is (not (ok? '(merge-with 0 {} m))) "bare Map Keyword Nat may be a custom-comparator sorted-map")
      (is (not (ok? '(merge-with 0 {:a 1} {:b 2}))) "two non-empty unsorted maps check callback")
      (is (not (ok? '(merge-with + (hash-map :a 1) m))) "bare Map may be a custom-comparator sorted-map")
      (is (not (ok? '(merge-with + {} m))) "bare Map may be a custom-comparator sorted-map")
      (is (not (ok? '(merge-with (fn [a b] b) {:a 1} rec))) "record param may be a sorted-map")
      (is (not (ok? '(merge-with + m m))) "bare Map may be a sorted-map")
      (is (not (ok? '(merge-with (fn [a b] b) rec rec))) "record param may be a sorted-map")
      (is (not (ok? '(merge-with + nil m {:a 1}))) "leading nil before bare Map is rejected")
      (is (not (ok? '(merge-with + (if x {:a 1} nil) m {:a 1}))) "Maybe HashMap before bare Map is rejected")
      (is (not (ok? '(merge-with + {:a 1} m mm))))
      (is (not (ok? '(merge-with + {:a 1} v))))
      (is (not (ok? '(merge-with + {:a 1} rec))) "open record may carry non-integer extra keys")
      (is (not (ok? '(merge-with (fn [a b] (if (pos? a) "s" b)) {:a 1} {:b 2} {:c 3}))) "third map sees widened String")
      (is (= (list ::ty/HashMap 'Any 'Any) (ty-of '(merge-with (fn [a b] "s") {} ma)))
          "merge-with-type widens value type to Any when a map may be sorted")
      (is (= (list ::ty/HashMap 'Keyword 'Any) (ty-of '(merge-with (fn [a b] "s") {} m))))
      (is (= (list ::ty/HashMap 'Keyword 'Nat) (ty-of '(merge-with + {} {:a 1})))))))

(deftest map-and-set-constructors-and-distinct-require-eq-safe-keys-and-elements
  (let [{:keys [ok?]} (make-core-fn-env)]
    (testing "=, not=, and writ.prove.term/same require scalar or eq-safe operands"
      (is (ok? '(= 1 m)))
      (is (ok? '(= m :a)))
      (is (ok? '(= nil m)))
      (is (ok? '(= "a" x)))
      (is (ok? '(not= 1 m)))
      (is (ok? '(not= :a x)))
      (is (ok? '(writ.prove.term/same 1 m)))
      (is (ok? '(writ.prove.term/same nil ma)))
      (is (ok? '(= [1 2] v)))
      (is (ok? '(= {:a 1} {:b 2})))
      (is (ok? '(not= {:a 1} (hash-map :b 2))))
      (is (ok? '(writ.prove.term/same {:a 1} {:b 2})))
      (is (ok? '(= #{1} #{2})))
      (is (not (ok? '(= {:a 1} m))) "bare Map may be a sorted-map")
      (is (not (ok? '(= {1 2} m))) "bare Map may be a sorted-map")
      (is (not (ok? '(= m {:a 1}))) "bare Map may be a sorted-map")
      (is (not (ok? '(not= {:a 1} m))) "bare Map may be a sorted-map")
      (is (not (ok? '(not= m m))) "two bare Maps may invoke comparator")
      (is (not (ok? '(writ.prove.term/same {:a 1} m))) "same calls contains? on bare Map")
      (is (not (ok? '(writ.prove.term/same #{1} st))) "same calls contains? on bare Set")
      (is (not (ok? '(= [{:a 1}] [m]))) "nested bare Map may throw on =")
      (is (not (ok? '(= x x))) "Any operands may hold sorted collections"))
    (testing "hash-map, array-map, hash-set, zipmap, set, and distinct"
      (is (ok? '(hash-map :a 1 :b m)) "non-eq-safe values are allowed when keys are eq-safe")
      (is (ok? '(array-map {:a 1} 0 {:b 2} 1)))
      (is (ok? '(hash-set {:a 1} {:b 2})))
      (is (ok? '(zipmap v v)))
      (is (ok? '(zipmap m st)))
      (is (ok? '(zipmap nil nil)))
      (is (ok? '(zipmap s v)))
      (is (ok? '(set v)))
      (is (ok? '(distinct v)))
      (is (ok? '(distinct s)))
      (is (not (ok? '(hash-map {:a 1} 0 m 1))) "bare Map key may throw on =")
      (is (not (ok? '(array-map {:a 1} 0 m 1))) "bare Map key may throw on =")
      (is (not (ok? '(hash-map {:a m} 0))) "nested bare Map inside key may throw on =")
      (is (not (ok? '(hash-set {:a 1} m))) "bare Map element may throw on =")
      (is (not (ok? '(zipmap [{:a 1} m] [0 1]))) "bare Map key in zipmap may throw on =")
      (is (not (ok? '(set [{:a 1} m]))) "bare Map element in set may throw on =")
      (is (not (ok? '(distinct [{:a 1} m]))) "bare Map element in distinct may throw on =")
      (is (not (ok? '(zipmap v n))))
      (is (not (ok? '(zipmap n v))))
      (is (not (ok? '(zipmap [] 5))))
      (is (not (ok? '(zipmap v)))))
    (testing "eq-safe? handles recursive data types with cycle guard"
      (let [tenv '{Tree {:arity 0 :params [] :ctors {leaf {:fields [Int]} node {:fields [Tree Tree]}}}
                   BadTree {:arity 0 :params [] :ctors {bleaf {:fields [(Map Keyword Int)]} bnode {:fields [BadTree BadTree]}}}
                   Box {:arity 1 :params [a] :ctors {box {:fields [a]}}}}]
        (is (ty/eq-safe? tenv 'Nil))
        (is (ty/eq-safe? tenv 'None))
        (is (ty/eq-safe? tenv 'Nat))
        (is (ty/eq-safe? tenv '(Maybe Keyword)))
        (is (ty/eq-safe? tenv (list ::ty/HashMap 'Keyword 'Nat)))
        (is (ty/eq-safe? tenv (list ::ty/HashSet 'Int)))
        (is (ty/eq-safe? tenv '(Vec Int)))
        (is (ty/eq-safe? tenv '(Tuple Nat Keyword)))
        (is (ty/eq-safe? tenv 'Tree))
        (is (ty/eq-safe? tenv '(Box Tree)))
        (is (not (ty/eq-safe? tenv 'BadTree)))
        (is (not (ty/eq-safe? tenv '(Box (Map Keyword Nat)))))
        (is (not (ty/eq-safe? tenv '(Map Keyword Nat))))
        (is (not (ty/eq-safe? tenv '(Set Nat))))
        (is (not (ty/eq-safe? tenv '{:a Nat})))
        (is (not (ty/eq-safe? tenv 'Any)))
        (is (not (ty/eq-safe? tenv (list ::ty/HashMap 'Keyword '(Map Keyword Nat)))))))
    (testing "whole-type? accepts strict types and rejects potentially lazy ones"
      (let [tenv '{Scan {:arity 0 :params [] :ctors {Take {:fields [Nat]} None {:fields [Nat]}}}
                   Tree {:arity 0 :params [] :ctors {leaf {:fields [Int]} node {:fields [Tree Tree]}}}
                   LazyTree {:arity 0 :params [] :ctors {lleaf {:fields [(List Int)]}}}}]
        (is (ty/whole-type? tenv 'Nat))
        (is (ty/whole-type? tenv 'Nil))
        (is (ty/whole-type? tenv 'Scan))
        (is (ty/whole-type? tenv 'Tree))
        (is (ty/whole-type? tenv '(Vec Int)))
        (is (ty/whole-type? tenv '(Map Keyword Nat)))
        (is (ty/whole-type? tenv '(Set Nat)))
        (is (not (ty/whole-type? tenv 'Any)))
        (is (not (ty/whole-type? tenv '(List Int))))
        (is (not (ty/whole-type? tenv '(Vec Any))))
        (is (not (ty/whole-type? tenv '(Tuple Nat Keyword))))
        (is (not (ty/whole-type? tenv '{:a Nat})))
        (is (not (ty/whole-type? tenv 'LazyTree)))))))

(deftest sequence-and-collection-core-fns-return-check
  (let [{:keys [ok?]} (make-core-fn-env)]
    (testing "butlast"
      (is (ok? '(butlast v)))
      (is (ok? '(butlast m)))
      (is (ok? '(butlast st)))
      (is (ok? '(butlast s)))
      (is (ok? '(butlast nil)))
      (is (not (ok? '(butlast n))))
      (is (not (ok? '(butlast x)))))
    (testing "key and val require a MapEntry"
      (is (ok? '(map key m)))
      (is (ok? '(map val m)))
      (is (ok? '(if (seq m) (key (first m)) :none)))
      (is (ok? '(if (seq m) (val (first m)) 0)))
      (is (not (ok? '(key tup))) "Tuple is not guaranteed to be a MapEntry")
      (is (not (ok? '(val tup))))
      (is (not (ok? '(key [:a 1]))))
      (is (not (ok? '(val [:a 1]))))
      (is (not (ok? '(key nil))))
      (is (not (ok? '(val nil))))
      (is (not (ok? '(key (first m)))) "empty map yields nil"))
    (testing "keyword and name"
      (is (ok? '(keyword x)))
      (is (ok? '(keyword s s)))
      (is (ok? '(keyword nil s)))
      (is (not (ok? '(keyword s nil))))
      (is (not (ok? '(keyword :a s))))
      (is (not (ok? '(keyword s :a))))
      (is (not (ok? '(keyword n s))))
      (is (not (ok? '(keyword))))
      (is (ok? '(name :a)))
      (is (ok? '(name s)))
      (is (ok? '(name sym)))
      (is (not (ok? '(name nil))))
      (is (not (ok? '(name n))))
      (is (not (ok? '(name x))))
      (is (not (ok? '(name (if x :a nil))))))
    (testing "map-indexed"
      (is (ok? '(map-indexed + v)))
      (is (ok? '(map-indexed vector m)))
      (is (ok? '(map-indexed (fn [idx e] (+ idx (val e))) m)))
      (is (not (ok? '(map-indexed + ks))))
      (is (not (ok? '(map-indexed vector n))))
      (is (not (ok? '(map-indexed (fn [idx] idx) v)))))
    (testing "sort-by"
      (is (ok? '(sort-by identity v)))
      (is (ok? '(sort-by inc < v)))
      (is (ok? '(sort-by identity < [])))
      (is (ok? '(sort-by identity (fn [a b] (- a b)) [])))
      (is (ok? '(sort-by key m)))
      (is (ok? '(sort-by val m)))
      (is (ok? '(sort-by (fn [e] (if (pos? e) e nil)) v)))
      (is (not (ok? '(sort-by identity n))))
      (is (not (ok? '(sort-by inc ks))))
      (is (not (ok? '(sort-by (fn [e] (if (pos? e) e :a)) v))) "incomparable key types")
      (is (not (ok? '(sort-by identity (fn [a b] :x) v))) "comparator must return number or boolean")
      (is (not (ok? '(sort-by identity (fn [a b] nil) v))))
      (is (not (ok? '(sort-by identity [] []))) "collection comparator throws ClassCastException even on empty input")
      (is (not (ok? '(sort-by identity {} []))) "map comparator throws ClassCastException even on empty input")
      (is (not (ok? '(sort-by identity #{} []))) "set comparator throws ClassCastException even on empty input")
      (is (not (ok? '(sort-by identity (list) []))) "list comparator throws ClassCastException even on empty input")
      (is (not (ok? '(sort-by identity (comp []) []))) "1-arg comp unwraps to collection comparator")
      (is (not (ok? '(sort-by identity 1 []))) "non-callable comparator rejected even on empty input")
      (is (not (ok? '(sort-by identity nil []))) "nil comparator rejected even on empty input"))
    (testing "subvec"
      (is (ok? '(subvec [1 2 3] 1)))
      (is (ok? '(subvec [1 2 3] 1 2)))
      (is (ok? '(subvec v 0)))
      (is (ok? '(subvec (vec xs) 0 (count (vec xs)))))
      (is (ok? '(subvec (mapv inc v) 0)))
      (is (ok? '(subvec (filterv pos? v) 0)))
      (is (ok? '(if (and (vector? xs) (<= 1 (count xs))) (subvec xs 1) [])))
      (is (ok? '(if (and (vector? sq) (<= 1 (count sq))) (subvec sq 1) [])))
      (is (not (ok? '(subvec xs 0))) "(List Int) includes non-vectors")
      (is (not (ok? '(subvec sq 0))) "(Seq Int) includes non-vectors")
      (is (not (ok? '(subvec (map inc v) 0))) "map returns a lazy seq, not a vector")
      (is (not (ok? '(subvec (filter pos? v) 0))) "filter returns a lazy seq, not a vector")
      (is (not (ok? '(subvec (list 1 2) 0))))
      (is (not (ok? '(subvec nil 0))))
      (is (not (ok? '(subvec [1 2] 0 3))))
      (is (not (ok? '(subvec [1 2] 2 1))))
      (is (not (ok? '(subvec [1 2] -1))))
      (is (not (ok? '(subvec [1 2] n)))))))

(deftest vec-typed-lemma-does-not-instantiate-on-non-vector-terms
  (let [forms '[(ns h.vec-lem)
                (defn vec-flag [w]
                  (if (empty? w)
                    (if (vector? w) 1 0)
                    (if (vector? w) 1 (vec-flag (rest w)))))]
        [defs own] (prover/definitions [['h.vec-lem forms]])
        recs (sc/recognizers {} '[(Vec Int) (List Int) (Vec (Vec Int)) (Tuple (Vec Int) Int)])
        rules (sc/lemma-rules {:name 'vec-only
                               :prop '(forall [w (Vec Int)] (= (h.vec-lem/vec-flag w) 1))}
                              defs {} own)
        types '{v (Vec Int) xs (List Int) tail {:writ/elems Int}}
        locals '[v xs]
        lower (fn [form] (tr/lower-term (tr/context own) locals form))
        ctx (rw/context {:defs (merge defs (:defs recs))
                         :types types
                         :tenv {}
                         :recognizers recs
                         :lemmas rules
                         :return-cache (atom [])})]
    (is (= 1 (count rules)))
    (testing "form-has-type? / has-type? rejects non-vectors for (Vec Int) while keeping (List Int)"
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '()))))
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '(list)))))
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '(list 1 2)))))
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '(rest xs)))))
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '(rest v)))))
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '(filter pos? v)))))
      (is (not (rw-known/has-type? ctx '(Vec Int) (lower '(map inc v)))))
      (is (not (rw-known/has-type? ctx '(Vec Int) [:sq 'tail])))
      (is (rw-known/has-type? ctx '(List Int) (lower '())))
      (is (rw-known/has-type? ctx '(List Int) (lower '(list 1 2))))
      (is (rw-known/has-type? ctx '(List Int) (lower '(rest xs))))
      (is (rw-known/has-type? ctx '(List Int) [:sq 'tail]))
      (is (rw-known/has-type? ctx '(Vec Int) 'v))
      (is (rw-known/has-type? ctx '(Vec Int) (lower '[])))
      (is (rw-known/has-type? ctx '(Vec Int) (lower '[1 2])))
      (is (rw-known/has-type? ctx '(Vec Int) (lower '(vec xs))))
      (is (rw-known/has-type? ctx '(Vec Int) [:sq 'tail :vector])))
    (testing "nested (Vec Int) inside compound recognizers rejects non-vector elements"
      (is (not (rw-known/has-type? ctx '(Vec (Vec Int)) (lower '[()]))))
      (is (not (rw-known/has-type? ctx '(Vec (Vec Int)) (lower '[(list 1 2)]))))
      (is (not (rw-known/has-type? ctx '(Tuple (Vec Int) Int) (lower '[() 1]))))
      (is (not (rw-known/has-type? ctx '(Tuple (Vec Int) Int) (lower '[(list 1 2) 1]))))
      (is (rw-known/has-type? ctx '(Vec (Vec Int)) (lower '[[]])))
      (is (rw-known/has-type? ctx '(Vec (Vec Int)) (lower '[[1 2]])))
      (is (rw-known/has-type? ctx '(Vec (Vec Int)) (lower '[v])))
      (is (rw-known/has-type? ctx '(Tuple (Vec Int) Int) (lower '[[] 1])))
      (is (rw-known/has-type? ctx '(Tuple (Vec Int) Int) (lower '[[1 2] 1])))
      (is (rw-known/has-type? ctx '(Tuple (Vec Int) Int) (lower '[v 1]))))
    (testing "(Vec Int)-typed lemma does not instantiate on concrete lists, (rest xs), or non-vector tails"
      (is (nil? (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag ())))))
      (is (nil? (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag (list 1 2))))))
      (is (nil? (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag (rest xs))))))
      (is (nil? (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag (rest v))))))
      (is (nil? (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag (filter pos? v))))))
      (is (nil? (rw-known/lemma-rewrite ctx [:app 'h.vec-lem/vec-flag [:sq 'tail]]))))
    (testing "(Vec Int)-typed lemma still instantiates on proven vectors"
      (is (= [:lit 1] (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag v)))))
      (is (= [:lit 1] (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag [])))))
      (is (= [:lit 1] (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag [1 2])))))
      (is (= [:lit 1] (rw-known/lemma-rewrite ctx (lower '(h.vec-lem/vec-flag (vec xs))))))
      (is (= [:lit 1] (rw-known/lemma-rewrite ctx [:app 'h.vec-lem/vec-flag [:sq 'tail :vector]]))))))

(def ^:private data-totality-tenv
  '{Alarm {:arity 0 :params [] :ctors {Alarm {:fields [Any Any]}}}
    Ev {:arity 0 :params [] :ctors {Ping {:fields [Int]} Pong {:fields [String]}}}
    MaybeInt {:arity 0 :params [] :ctors {Just {:fields [Int]} Nothing {:fields []}}}
    Item {:arity 0 :params [] :ctors {Item {:fields [Nat]}}}
    Node {:arity 0 :params [] :ctors {Leaf {:fields [Int]} Branch {:fields [Node Node]}}}})

(defn- prove-data-law
  [prop & {:keys [total] :or {total true}}]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :own {} :tenv data-totality-tenv
                                       :target 'none :allow-vacuous true :total total}))))

(deftest filterv-over-data-elements-totality
  (testing "exhaustive case over data elements in filterv is proved total"
    (is (prove-data-law '(forall [t (Vec Alarm)]
                           (forall [r Any]
                             (or (filterv (fn [x] (case (first x) :Alarm (let [[_ k] x] (not= k r)))) t) true)))))
    (is (prove-data-law '(forall [t (Vec Ev)]
                           (or (filterv (fn [x] (case (first x)
                                                  :Ping (pos? (second x))
                                                  :Pong (string? (second x)))) t) true))))
    (is (prove-data-law '(forall [t (Vec MaybeInt)]
                           (or (filterv (fn [x] (case (first x)
                                                  :Just (pos? (second x))
                                                  :Nothing false)) t) true)))))
  (testing "throwing callbacks, non-exhaustive cases, and bad field uses stay refused"
    (is (not (prove-data-law '(forall [t (Vec Alarm)]
                                (or (filterv (fn [x] (nth [] 0)) t) true))))
        "throwing callback in filterv")
    (is (not (prove-data-law '(forall [t (Vec Ev)]
                                (or (filterv (fn [x] (case (first x) :Ping (pos? (second x)))) t) true))))
        "non-exhaustive case missing :Pong")
    (is (not (prove-data-law '(forall [t (Vec Alarm)]
                                (or (filterv (fn [x] (case (first x) :Other true)) t) true))))
        "wrong constructor tag")
    (is (not (prove-data-law '(forall [t (Vec Alarm)]
                                (or (filterv (fn [x] (case (first x) :Alarm (pos? (second x)))) t) true))))
        "Any field may not be an integer")
    (is (not (prove-data-law '(forall [t (Vec Alarm)]
                                (=> (pos? (count t))
                                    (or (filterv (fn [x] (case (first x) :Alarm true)) (assoc t 0 42)) true)))))
        "assoc of non-Alarm value into (Vec Alarm)")
    (is (not (prove-data-law '(forall [t (Vec Item)]
                                (=> (pos? (count t))
                                    (<= 0 (second (nth (assoc t 0 [:Item -5]) 0)))))
                             :total false))
        "assoc of negative field into (Vec Item) with Nat field")
    (is (not (prove-data-law '(forall [t (Vec Node)]
                                (or (filterv (fn [x] (case (first x) :Leaf true :Branch false)) t) true))))
        "recursive data type gives up cleanly")))

(deftest equal-arity-constructor-assoc-round-trip
  (is (prove-data-law '(forall [t (Vec Ev)]
                         (=> (pos? (count t))
                             (or (filterv (fn [x] (case (first x)
                                                    :Ping (pos? (second x))
                                                    :Pong (string? (second x))))
                                          (assoc t 0 (nth t 0)))
                                 true))))
      "round-trip (assoc t 0 (nth t 0)) over equal-arity constructors")
  (is (prove-data-law '(forall [t (Vec Ev)]
                         (=> (pos? (count t))
                             (= (nth (assoc t 0 (nth t 0)) 0) (nth t 0))))
                      :total false)
      "round-trip equality after assoc over equal-arity constructors")
  (is (prove-data-law '(forall [t (Vec Ev)]
                         (forall [c Bool]
                           (=> (pos? (count t))
                               (or (filterv (fn [x] (case (first x)
                                                      :Ping (pos? (second x))
                                                      :Pong (string? (second x))))
                                            (assoc t 0 (if c [:Ping 1] [:Pong "a"])))
                                   true)))))
      "assoc of conditional equal-arity constructors")
  (is (prove-data-law '(forall [t (Vec Ev)]
                         (=> (pos? (count t))
                             (let [e (nth t 0)]
                               (or (filterv (fn [x] (case (first x)
                                                      :Ping (pos? (second x))
                                                      :Pong (string? (second x))))
                                            (assoc t 0 [(first e) (second e)]))
                                   true)))))
      "assoc with reconstructed symbolic tag and guarded field")
  (is (not (prove-data-law '(forall [t (Vec Ev)]
                              (forall [c Bool]
                                (=> (pos? (count t))
                                    (or (filterv (fn [x] (case (first x)
                                                           :Ping (pos? (second x))
                                                           :Pong (string? (second x))))
                                                 (assoc t 0 [(if c :Ping :Pong) 1]))
                                        true))))))
      "symbolic tag with wrong field type for one branch stays refused"))

(deftest concrete-collection-writes-into-any-fields
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (or (filterv (fn [x] (case (first x) :Alarm (let [[_ k] x] (not= k 0))))
                                          (assoc t 0 [:Alarm {:id 1} nil]))
                                 true))))
      "assoc with map in Any field")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (or (filterv (fn [x] (case (first x) :Alarm (let [[_ k v] x] (and (not= k 0) (some? v)))))
                                          (assoc t 0 [:Alarm [1 {:a 2}] #{:k}]))
                                 true))))
      "assoc with nested vector/map/set in Any fields")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (not= (second (nth (assoc t 0 [:Alarm {:id 1} nil]) 0)) 42)))
                      :total false)
      "collection written to Any field is distinct from scalar")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (or (filterv (fn [x] (case (first x) :Alarm (let [[_ k] x] (not= k 0))))
                                          (assoc (conj t [:Alarm {:id 1} nil]) 0 [:Alarm 5 nil]))
                                 true))))
      "assoc after conj with collection in Any field")
  (is (not (prove-data-law '(forall [t (Vec Alarm)]
                              (=> (pos? (count t))
                                  (or (pos? (second (nth (assoc t 0 [:Alarm {:id 1} nil]) 0))) true)))))
      "numeric test on collection written to Any field stays refused under :total")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (= (second (nth (assoc t 0 [:Alarm {:id 1} nil]) 0)) {:id 1})))
                      :total false)
      "round-trip equality for direct concrete collection write into Any field")
  (is (not (prove-data-law '(forall [t (Vec Alarm)]
                              (=> (pos? (count t))
                                  (= (second (nth (assoc t 0 [:Alarm {:id 1} nil]) 0)) {:id 2})))
                           :total false))
      "distinct concrete collection does not equal written collection")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (forall [i Nat]
                           (=> (and (pos? (count t)) (= i 0))
                               (= (second (nth (assoc t 0 [:Alarm {:id 1} nil]) i)) {:id 1}))))
                      :total false)
      "round-trip equality through guarded symbolic index read")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (forall [c Bool]
                           (=> (pos? (count t))
                               (= (second (nth (assoc t 0 (if c [:Alarm {:id 1} nil] [:Alarm {:id 2} nil])) 0))
                                  (if c {:id 1} {:id 2})))))
                      :total false)
      "round-trip equality for conditional concrete collection write")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (= (second (nth (assoc (assoc t 0 [:Alarm {:id 1} nil]) 0 [:Alarm 5 nil]) 0)) 5)))
                      :total false)
      "later write overwrites earlier concrete collection write")
  (is (not (prove-data-law '(forall [t (Vec Alarm)]
                              (=> (pos? (count t))
                                  (= (second (nth (assoc (assoc t 0 [:Alarm {:id 1} nil]) 0 [:Alarm 5 nil]) 0)) {:id 1})))
                           :total false))
      "overwritten concrete collection is no longer read back")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (= (second (nth (assoc (conj t [:Alarm {:id 1} nil]) 0 [:Alarm 5 nil]) (count t))) {:id 1})))
                      :total false)
      "round-trip equality for untouched suffix element with concrete collection")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (= (second (nth (assoc (conj t [:Alarm 0 nil]) (count t) [:Alarm {:id 1} nil]) (count t))) {:id 1}))
                      :total false)
      "round-trip equality for direct write to suffix element with concrete collection"))

(deftest literal-false-record-field-vector-assoc
  (is (not (prove-data-law '(forall [t (Vec {:flag false})]
                              (=> (pos? (count t))
                                  (= false (:flag (nth (assoc t 0 {:flag true}) 0)))))
                           :total false))
      "writing {:flag true} into (Vec {:flag false}) must not force false on read")
  (is (not (prove-data-law '(forall [t (Vec {:flag false})]
                              (=> (pos? (count t))
                                  (if (:flag (nth (assoc t 0 {:flag true}) 0))
                                    (nth [] 0)
                                    true)))))
      "writing {:flag true} into (Vec {:flag false}) must not hide throw under :total"))

(deftest opaque-sequence-ops-on-any-fields-require-seq-proof
  (doseq [op '[count first rest seq empty? second next]]
    (is (not (prove-data-law (list 'forall ['t '(Vec Alarm)]
                                   (list 'or
                                         (list 'filterv
                                               (list 'fn ['x]
                                                     (list 'case '(first x)
                                                           :Alarm (list 'let '[[_ k] x]
                                                                        (list 'if '(or (integer? k) (keyword? k)
                                                                                       (symbol? k) (char? k) (boolean? k))
                                                                              false
                                                                              (list 'some? (list op 'k))))))
                                               't)
                                         true))))
        (str op " on Any field after excluding scalars still risks non-int numbers like 1.5")))
  (doseq [op '[count first rest seq empty? second next]]
    (is (prove-data-law (list 'forall ['t '(Vec Alarm)]
                              (list 'or
                                    (list 'filterv
                                          (list 'fn ['x]
                                                (list 'case '(first x)
                                                      :Alarm (list 'let '[[_ k] x]
                                                                   (list 'if '(or (sequential? k) (map? k) (set? k)
                                                                                  (string? k) (nil? k))
                                                                         (list 'some? (list op 'k))
                                                                         false))))
                                          't)
                                    true)))
        (str op " on Any field succeeds under :total when seq compatibility is proved"))))

(deftest sort-by-over-updated-vec-preserves-element-type
  (is (prove-data-law '(forall [t (Vec Any)]
                         (=> (pos? (count t))
                             (= (count (sort-by (fn [x] (if (integer? x) (+ x 0) 0))
                                                (assoc t 0 {:id 1})))
                                (count t)))))
      "sort-by over updated Vec Any with concrete collection write")
  (is (prove-data-law '(forall [t (Vec Alarm)]
                         (=> (pos? (count t))
                             (= (count (sort-by (fn [x] (case (first x)
                                                          :Alarm (let [[_ _ e] x] (if (integer? e) (+ e 0) 0))))
                                                (assoc t 0 [:Alarm {:id 1} 5])))
                                (count t)))))
      "sort-by over updated Vec Alarm with concrete collection in Any field"))

(deftest record-preserving-reduce-validates-any-and-data-writes
  (is (prove-data-law '(forall [xs (Vec Int)]
                         (forall [t (Vec Any)]
                           (=> (pos? (count t))
                               (= (:k (reduce (fn [acc _]
                                                (assoc acc :v (assoc (:v acc) 0 {:id 1})))
                                              {:k 1 :v t}
                                              xs))
                                  1))))
                      :total false)
      "record-preserving reduce accepts concrete collection write into Vec Any field")
  (is (prove-data-law '(forall [xs (Vec Int)]
                         (forall [t (Vec Alarm)]
                           (=> (pos? (count t))
                               (= (:k (reduce (fn [acc _]
                                                (assoc acc :v (assoc (:v acc) 0 [:Alarm {:id 1} 5])))
                                              {:k 1 :v t}
                                              xs))
                                  1))))
                      :total false)
      "record-preserving reduce accepts data element write into Vec Alarm field"))

(deftest vector-specialized-helper-bodies-require-vector-arguments
  (let [forms '[(ns h.ns)
                (defn helper [v] (conj v 1))
                (defn helper2 [v xs] (into v xs))
                (defn helper3 [[a :as v]] (conj v a))
                (defn plain-len [v] (count v))]
        own (tr/own-names [['h.ns forms]])
        sigs {'h.ns/helper {:params '[(Vec Int)]}
              'h.ns/helper2 {:params '[(Vec Int) (List Int)]}
              'h.ns/helper3 {:params '[(Vec Int)]}
              'h.ns/plain-len {:params '[(Vec Int)]}}
        defs (tr/defs-of (assoc (tr/context own) :sigs sigs) 'h.ns forms)
        types {'v '(Vec Int) 'xs '(List Int) 'sq (list ::ty/Seq 'Int)}
        locals (vec (keys types))
        lower (fn [form] (tr/lower-term (tr/context own) locals form))
        ctx (rw/context {:defs defs :types types :tenv {} :return-cache (atom [])})
        ctx-with-ret (rw/context {:defs defs :types types :tenv {} :return-cache (atom [])
                                  :params {'h.ns/helper '[(Vec Int)]
                                           'h.ns/helper2 '[(Vec Int) (List Int)]}
                                  :trusted-rets {'h.ns/helper '(Vec Int)
                                                 'h.ns/helper2 '(Vec Int)}})
        ok? (fn [c form] (returns-check/goal-returns? c #{} (lower form)))]
    (is (= '#{v} (:vector-params (get defs 'h.ns/helper))))
    (is (= '#{v} (:vector-params (get defs 'h.ns/helper2))))
    (is (= '#{p__0} (:vector-params (get defs 'h.ns/helper3))))
    (is (nil? (:vector-params (get defs 'h.ns/plain-len))))
    (doseq [c [ctx ctx-with-ret]]
      (testing "non-vector arguments to vector-specialized helpers are rejected"
        (is (not (ok? c '(subvec (helper (list 1 2)) 0))))
        (is (not (ok? c '(subvec (helper xs) 0))))
        (is (not (ok? c '(subvec (helper sq) 0))))
        (is (not (ok? c '(subvec (helper2 (list 1 2) [3]) 0))))
        (is (not (ok? c '(subvec (helper2 xs [3]) 0))))
        (is (not (ok? c '(subvec (helper3 (list 1 2)) 0)))))
      (testing "vector arguments to vector-specialized helpers still pass"
        (is (ok? c '(subvec (helper [1 2]) 0)))
        (is (ok? c '(subvec (helper v) 0)))
        (is (ok? c '(subvec (helper2 [1 2] [3]) 0)))
        (is (ok? c '(subvec (helper2 v [3]) 0)))
        (is (ok? c '(subvec (helper2 v xs) 0)))
        (is (ok? c '(subvec (helper3 [1 2]) 0)))
        (is (ok? c '(subvec (helper3 v) 0)))))
    (testing "rewriter does not unfold vector-specialized helper on a non-vector"
      (is (not= [:lit true] (rw/normalize ctx (lower '(vector? (helper (list 1 2)))))))
      (is (not= [:lit true] (rw/normalize ctx (lower '(vector? (helper2 (list 1 2) [3]))))))
      (is (= [:lit true] (rw/normalize ctx (lower '(vector? (helper [1 2]))))))
      (is (= [:lit true] (rw/normalize ctx (lower '(vector? (helper v)))))))
    (testing "unspecialized Vec-typed helper still works on non-vectors"
      (is (ok? ctx '(plain-len (list 1 2)))))))

(deftest nullable-list-symbolic-totality
  (let [tenv '{Box {:arity 0 :params [] :ctors {Box {:fields [(List Int)]}}}}
        prove-total (fn [prop & {:keys [total] :or {total true}}]
                      (boolean (:proved (prover/prove-law {:prop prop :defs {} :own {} :tenv tenv
                                                           :target 'none :allow-vacuous true :total total}))))]
    (testing "direct (List Int) binder may be nil"
      (is (not (prove-total '(forall [xs (List Int)]
                               (if (nil? xs) (nth [] 0) true))))
          "nil? branch on (List Int) is reachable under :total")
      (is (not (prove-total '(forall [xs (List Int)]
                               (not (nil? xs)))
                            :total false))
          "(List Int) is nullable"))
    (testing "nested Box (List Int) field in (Vec Box) may be nil"
      (is (not (prove-total '(forall [xs (Vec Box)]
                               (or (filterv (fn [x] (if (nil? (second x)) (nth [] 0) true)) xs) true))))
          "nil? branch on Box's (List Int) field is reachable under :total"))
    (testing "positive cases: nil and (List Int) fit Box constructor and vector assoc soundly"
      (is (prove-total '(forall [v (Vec Box)]
                          (=> (pos? (count v))
                              (or (filterv (fn [x] (case (first x) :Box (zero? (count (second x)))))
                                           (assoc v 0 [:Box nil]))
                                  true))))
          "assoc [:Box nil] into (Vec Box) is total")
      (is (prove-total '(forall [v (Vec Box)]
                          (forall [xs (List Int)]
                            (=> (pos? (count v))
                                (or (filterv (fn [x] (case (first x) :Box (zero? (count (second x)))))
                                             (assoc v 0 [:Box xs]))
                                    true)))))
          "assoc [:Box xs] with (List Int) into (Vec Box) is total")
      (is (prove-total '(forall [v (Vec Box)]
                          (=> (pos? (count v))
                              (nil? (second (nth (assoc v 0 [:Box nil]) 0)))))
                       :total false)
          "nil written into Box's (List Int) field reads back as nil"))))

(deftest rewrite-prune-and-int-valued-guard-vector-specialized-helpers
  (let [forms '[(ns h.prune)
                (defn map-conj [v] (map identity (conj v 3)))
                (defn count-conj [v] (count (conj v 3)))]
        own (tr/own-names [['h.prune forms]])
        sigs {'h.prune/map-conj {:params '[(Vec Int)]}
              'h.prune/count-conj {:params '[(Vec Int)]}}
        defs (tr/defs-of (assoc (tr/context own) :sigs sigs) 'h.prune forms)
        types '{v (Vec Int) xs (List Int)}
        locals (vec (keys types))
        lower (fn [form] (tr/lower-term (tr/context own) locals form))
        ctx (rw/context {:defs defs :types types :tenv {} :return-cache (atom [])})]
    (is (= '#{v} (:vector-params (get defs 'h.prune/map-conj))))
    (is (= '#{v} (:vector-params (get defs 'h.prune/count-conj))))
    (testing "prune does not substitute vector-specialized body for non-vector argument"
      (is (not= [:lit 1] (rw/normalize ctx (lower '(nth (map-conj (list 1 2)) 0)))))
      (is (= [:lit 1] (rw/normalize ctx (lower '(nth (map-conj [1 2]) 0))))))
    (testing "int-valued? does not substitute vector-specialized body for non-vector argument"
      (is (not (#'rw-known/int-valued? ctx (lower '(count-conj (list 1 2))))))
      (is (not (#'rw-known/int-valued? ctx (lower '(count-conj xs)))))
      (is (#'rw-known/int-valued? ctx (lower '(count-conj [1 2]))))
      (is (#'rw-known/int-valued? ctx (lower '(count-conj v)))))))

(deftest source-vector-metadata-cannot-trigger-vector-specialization
  (let [forms (read-string
                "[(ns h.meta)
                  (defn helper [^:vector xs] (conj xs 3))
                  (defn helper-ns [^{:writ.prove.translate/vector true} xs] (conj xs 3))
                  (defn helper-deps [^{:writ.prove.translate/vector-deps #{xs}} xs] (conj xs 3))]")
        own (tr/own-names [['h.meta forms]])
        defs (tr/defs-of (tr/context own) 'h.meta forms)
        lower (fn [form] (tr/lower-term (tr/context own) '[] form))
        ctx (rw/context {:defs defs :types {} :tenv {} :return-cache (atom [])})
        ok? (fn [form] (returns-check/goal-returns? ctx #{} (lower form)))]
    (doseq [q '[h.meta/helper h.meta/helper-ns h.meta/helper-deps]]
      (let [d (get defs q)]
        (is (= [:call 'conj 'xs [:lit 3]] (:body d)) (str q))
        (is (not= :vector (term/sq-kind (:body d))) (str q))
        (is (nil? (:vector-params d)) (str q))
        (is (every? (comp nil? meta) (:params d)) (str q))))
    (is (not (ok? '(subvec (helper (list 1 2)) 0))))
    (is (not (ok? '(subvec (helper-ns (list 1 2)) 0))))
    (is (not (ok? '(subvec (helper-deps (list 1 2)) 0))))
    (testing "source metadata on law locals cannot trigger specialization either"
      (let [t (tr/lower-term (tr/context own) [(with-meta 'xs {:vector true})] '(conj xs 3))]
        (is (= [:call 'conj 'xs [:lit 3]] t))
        (is (not= :vector (term/sq-kind t)))))))

(deftest user-data-types-named-entry-seq-ne-do-not-collide-with-internal-types
  (let [tenv '{Entry {:arity 2 :params [k v] :ctors {MkEntry {:fields [k v]}}}
               Seq {:arity 1 :params [a] :ctors {MkSeq {:fields [a]}}}
               Ne {:arity 1 :params [a] :ctors {MkNe {:fields [a]}}}}
        types '{e (Entry Keyword Nat)
                sq-data (Seq Int)
                ne-data (Ne Int)
                i Int}
        ctx (rw/context {:types types :tenv tenv :return-cache (atom [])})
        locals (vec (keys types))
        ok? (fn [form]
              (returns-check/goal-returns? ctx #{} (tr/lower-term (tr/context {}) locals form)))]
    (testing "user-defined (data Entry [k v] ...) is not treated as an internal MapEntry"
      (is (not (ok? '(key e))))
      (is (not (ok? '(val e))))
      (is (not (ok? '(into {} [e])))))
    (testing "user-defined (data Seq [a] ...) is not treated as an internal sequence"
      (is (not (ok? '(into sq-data [1]))))
      (is (not (ok? '(if (and (<= 0 i) (< i (count sq-data))) (nth sq-data i) 0)))))
    (testing "user-defined (data Ne [a] ...) is not treated as an internal non-empty seq"
      (is (not (ok? '(into ne-data [1]))))
      (is (not (ok? '(if (and (<= 0 i) (< i (count ne-data))) (nth ne-data i) 0))))
      (is (not (ok? '(if ne-data (inc (first ne-data)) 0)))))))
