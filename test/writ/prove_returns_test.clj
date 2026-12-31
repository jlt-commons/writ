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
            [writ.prove.rewrite :as rw]
            [writ.prove.scheme :as sc]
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
