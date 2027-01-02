(ns writ.prove-ends-test
  "A call of a recursive fn returns only where the fn is shown to end.  A
  law proved says it holds or its code gives no value, so one whose lemma
  loops at an input says nothing there: beside each loop, the false law
  that reading the lemma there would prove."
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

(def ^:private fns
  "Each of the first group loops at some n past 0 (spins at each below it),
  or at an empty v, and each of the second ends."
  '[(ns ends.fns)
    (declare tock)
    (defn spin [n] (if (pos? n) (spin (inc n)) 0))
    (defn stuck [n] (if (pos? n) (stuck n) 0))
    (defn spins [n] (if (= n 0) 0 (spins (dec n))))
    (defn spin-loop [n] (loop [i n] (if (pos? i) (recur (inc i)) 0)))
    (defn tick [n] (if (pos? n) (tock n) 0))
    (defn tock [n] (if (pos? n) (tick n) 0))
    (defn calls-spin [n] (+ 0 (ends.fns/spin n)))
    (defn named [n] (if (pos? n) (ends.fns/named n) 0))
    (defn self-applied [f n] (if (pos? n) (f f n) 0))
    (defn over [f n] (if (pos? n) (f (dec n)) 0))
    (defn over-self [n] (if (pos? n) (over (fn [m] (over-self (inc m))) n) 0))
    (defn walks [f n] (if (zero? n) (f 1) (walks f (dec n))))
    (defn walks-back [n] (if (pos? n) (walks walks-back n) 0))
    (defn maps-self [n] (if (pos? n) (count (map maps-self (list n))) 0))
    (defn climbs [n] (if (< 1 n) (climbs (if (even? n) (quot n 2) (inc (* 3 n)))) 0))
    (defn waits [v] (if (empty? v) (waits v) 0))
    (defn waits-loop [v] (loop [i 0] (if (empty? v) (recur (inc i)) i)))
    (declare waits-tock)
    (defn waits-tick [v] (if (empty? v) (waits-tock v) 0))
    (defn waits-tock [v] (if (empty? v) (waits-tick v) 0))
    (defn calls-waits [v] (+ 0 (waits v)))
    (defn over-list [f v] (f v))
    (defn some-in? [v] (if (empty? v) false (if (empty? (rest v)) true (some-in? (rest v)))))
    (defn seven-past-0 [n] (if (pos? n) 7 1))

    (declare od)
    (defn ones [n] (if (even? (* n (inc n))) 1 (ones (inc n))))
    (defn down [n] (if (pos? n) (down (dec n)) 0))
    (defn size [v] (if (empty? v) 0 (inc (size (rest v)))))
    (defn size-loop [v] (loop [v v k 0] (if (empty? v) k (recur (rest v) (inc k)))))
    (defn up [v i] (if (< i (count v)) (up v (inc i)) 0))
    (defn ev [n] (if (pos? n) (od (dec n)) 0))
    (defn od [n] (if (pos? n) (ev (dec n)) 0))
    (defn each [f v] (if (empty? v) 0 (if (f (first v)) (each f (rest v)) 0)))])

(def ^:private sigs
  '{ends.fns/spins {:params [Nat] :ret Nat}})

(def ^:private known
  (let [[defs own] (prover/definitions [['ends.fns fns]] sigs)]
    {:defs defs :own own :tenv {} :target 'ends.fns :allow-vacuous true}))

(defn- qualified [body]
  (let [names (set (keep #(when (and (seq? %) (= 'defn (first %))) (second %)) fns))]
    (walk/postwalk #(if (contains? names %) (symbol "ends.fns" (name %)) %) body)))

(defn- goal-of [vars form]
  (first (:goals (sc/goal (tr/context (:own known)) vars (qualified form)))))

(defn- returns-at?
  "Does the return check say (= 0 form) returns, its variables of types?"
  [types form]
  (returns/goal-returns? (rw/context (assoc known :types types :fuel 100000)) #{}
                         (goal-of (vec (keys types)) (list '= 0 form))))

(defn- closed [bs body]
  (reduce (fn [acc [x t]] (list 'forall [x t] acc)) (qualified body) (reverse (partition 2 bs))))

(defn- check-ok?
  "Does writ.check/check-defn accept `form` under full descent checking?"
  [form]
  (try (binding [ck/*affine* false ck/*descend-all* true]
         (ck/check-defn form)
         true)
       (catch clojure.lang.ExceptionInfo _ false)))

(defn- book-ok?
  "Does writ.book/check-book accept `forms` under full descent checking?"
  [forms]
  (try (binding [ck/*affine* false ck/*descend-all* true]
         (book/check-book forms)
         true)
       (catch clojure.lang.ExceptionInfo _ false)))

(defn- proved? [bs body lemmas]
  (:proved (prover/prove-law (assoc known :prop (closed bs body)
                                    :lemmas (for [[n bs body] lemmas] {:name n :prop (closed bs body)})))))

(def ^:private loops
  "What loops at each n past 0, or at one."
  '[(spin n) (stuck n) (spin-loop n) (tick n) (tock n) (calls-spin n) (named n)
    (self-applied self-applied n) (over-self n) (walks-back n) (maps-self n)
    (over spin n) (over (fn [m] (spin (inc m))) n)
    (each spin (list n)) (reduce + 0 (map spin (list n)))])

(deftest a-fn-that-loops-is-not-taken-to-return
  (doseq [form loops, ty '[Nat Int]]
    (is (not (returns-at? {'n ty} form)) (pr-str form ty))))

(deftest a-lemma-that-loops-somewhere-says-nothing-there
  ;; its hypothesis loops at [] alone, where the law it would prove is false
  (doseq [form '[(waits v) (waits-loop v) (waits-tick v) (calls-waits v) (each waits (list v)) (over-list waits v)]]
    (is (not (proved? '[v (Vec Int)] '(some-in? v)
                      [['l '[v (Vec Int)] (list '=> (list 'vector form) '(some-in? v))]]))
        (pr-str form))))

(deftest a-termination-law-is-no-proof-that-a-fn-ends
  ;; climbs is not known to loop, nor to end: a law that its measure falls
  ;; is refuted by no small value, and says so of none untried
  (let [decreases ['climbs:decreases:1 '[n Nat] '(=> (< 1 n) (climbs n))]]
    (is (not (returns-at? '{n Nat} '(climbs n))))
    (is (not (proved? '[n Nat] '(= 1 (seven-past-0 n))
                      [decreases ['l '[n Nat] '(=> (vector (climbs n)) (= 1 (seven-past-0 n)))]])))))

(deftest a-replay-asks-again-whether-a-fn-ends
  (let [args (assoc known :prop (closed '[n Nat] '(= 1 (ones n)))
                          :lemmas [{:name 'l :prop (closed '[n Nat] '(= (ones n) (if (= 0 (down n)) 1 1)))}])
        {:keys [proved trace lemmas]} (prover/prove-law args)
        replayed? (fn [args] (:proved (prover/prove-law (assoc args :replay trace :replay-only true))))]
    (is proved)
    (is (= '[l] (vec lemmas)))
    (is (replayed? args))
    (is (not (replayed? (update-in args [:defs 'ends.fns/down] dissoc :ends))))))

(deftest a-fn-that-descends-is-taken-to-return
  (doseq [[types form] '[[{n Nat} (down n)] [{n Int} (down n)] [{v (Vec Int)} (size v)]
                         [{v (Vec Int)} (size-loop v)] [{v (Vec Int) i Nat} (up v i)]
                         [{n Nat} (ev n)] [{n Nat} (od n)] [{v (Vec Nat)} (each down v)]
                         [{v (Vec Nat)} (each (fn [n] (inc (down n))) v)]
                         [{v (Vec Nat)} (reduce + 0 (map down v))]]]
    (is (returns-at? types form) (pr-str types form))))

(deftest a-fn-ends-at-the-types-it-is-shown-to-end-at
  (is (returns-at? '{n Nat} '(spins n)))
  (is (not (returns-at? '{n Int} '(spins n))) "dec takes a negative on for ever"))

(deftest a-type-s-recognizer-ends
  ;; its :ends is given, not worked out: the rule says the same of its code
  (let [tenv '{Tree {:arity 0 :params [] :ctors {leaf {:fields [Int]} node {:fields [Tree (List Forest) Tree]}}}
               Forest {:arity 0 :params [] :ctors {none {:fields []} some {:fields [Tree Forest]}}}}
        {:keys [defs]} (sc/recognizers tenv '[Tree Forest (List Int) (Vec Tree) (Tuple Tree Int)])
        plain (fn [body] (walk/postwalk #(if (and (symbol? %) (namespace %)) (symbol (name %)) %) (t/show body)))
        [shown] (prover/definitions
                  [['shown.types (concat ['(ns shown.types) (cons 'declare (map (comp symbol name) (keys defs)))]
                                         (for [[q {:keys [params body]}] defs]
                                           (list 'defn (symbol (name q)) '[x] (plain (t/subst body (zipmap params '[x]))))))]])]
    (is (= 5 (count (filter :recursive? (vals shown)))))
    (doseq [[q d] defs :let [d2 (get shown (symbol "shown.types" (name q)))] :when (:recursive? d2)]
      (is (= '[Any] (:ends d) (:ends d2)) (str q)))))

(deftest large-literal-bounds-do-not-exhaust-memory
  (let [forms '[(ns ends.big)
                (defn big-long [n] (if (> n 9223372036854775800) (big-long (dec n)) 0))
                (defn big-int [n] (if (> n 100000000000000000000N) (big-int (dec n)) 0))
                (defn max-long-gt [n] (if (> n 9223372036854775807) (max-long-gt (dec n)) 0))
                (defn max-long-ge [n] (if (>= n 9223372036854775807) (max-long-ge (dec n)) 0))
                (defn huge-sub-ok [n] (if (>= n 100000000000000000000N)
                                        (huge-sub-ok (- n 100000000000000000000N))
                                        0))
                (defn huge-sub-short [n] (if (>= n 99999999999999999999N)
                                           (huge-sub-short (- n 100000000000000000000N))
                                           0))
                (defn guarded-any [n] (if (and (integer? n) (> n 100000000000000000000N))
                                        (guarded-any (dec n))
                                        0))]
        [defs own] (prover/definitions [['ends.big forms]])
        ctx {:defs defs :own own :tenv {} :target 'ends.big :allow-vacuous true}
        ret? (fn [types form]
               (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                 (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
    (is (= '[Int] (:ends (defs 'ends.big/big-long))))
    (is (= '[Int] (:ends (defs 'ends.big/big-int))))
    (is (= '[Int] (:ends (defs 'ends.big/max-long-gt))))
    (is (= '[Int] (:ends (defs 'ends.big/max-long-ge))))
    (is (= '[Int] (:ends (defs 'ends.big/huge-sub-ok))))
    (is (nil? (:ends (defs 'ends.big/huge-sub-short))))
    (is (= '[Any] (:ends (defs 'ends.big/guarded-any))))
    (testing "large double inputs cannot slip past numeric descent"
      (is (not (ret? '{n Any} '(ends.big/big-int n))))
      (is (not (ret? '{n Double} '(ends.big/big-int n))))
      (is (ret? '{n Int} '(ends.big/big-int n)))
      (is (ret? '{n Int} '(ends.big/huge-sub-ok n))))))

(deftest breaking-a-nat-invariant-rejects-zero-guarded-descent
  (let [forms '[(ns ends.nat)
                (defn breaks-nat [j i]
                  (if (pos? j)
                    (breaks-nat (dec j) -1)
                    (if (zero? i) 0 (breaks-nat j (dec i)))))
                (defn breaks-nat-let-alias [a b c]
                  (let [z b]
                    (if (pos? a)
                      (breaks-nat-let-alias (dec a) -1 z)
                      (if (zero? c) 0 (breaks-nat-let-alias a b (dec c))))))
                (defn breaks-coll-nat [v n]
                  (if (empty? v)
                    (if (= n 0) 0 (breaks-coll-nat v (dec n)))
                    (breaks-coll-nat (rest v) (dec n))))
                (defn breaks-loop-nat [n]
                  (loop [j n i 0]
                    (if (pos? j)
                      (recur (dec j) -1)
                      (if (zero? i) 0 (recur j (dec i))))))
                (defn breaks-nested-nat [n]
                  (loop [a n b 0]
                    (if (pos? a)
                      (recur (dec a) -1)
                      (loop [c b]
                        (if (zero? c) 0 (recur (dec c)))))))
                (defn breaks-int-double [a b]
                  (let [z b]
                    (if (pos? a)
                      (breaks-int-double (dec a) 1.0e30)
                      (if (pos? b) (breaks-int-double a (dec z)) 0))))
                (defn bounce-same-col [i b]
                  (if (zero? i)
                    (if (< i b) (bounce-same-col (inc i) b) 0)
                    (bounce-same-col (dec i) b)))
                (defn valid-loop-dec [v]
                  (loop [xs v n 0]
                    (if (empty? xs) n (recur (rest xs) (dec n)))))]
        [defs own] (prover/definitions [['ends.nat forms]])
        ctx {:defs defs :own own :tenv {} :target 'ends.nat :allow-vacuous true}
        ret? (fn [types form]
               (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                 (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
    (is (nil? (:ends (defs 'ends.nat/breaks-nat))))
    (is (nil? (:ends (defs 'ends.nat/breaks-nat-let-alias))))
    (is (nil? (:ends (defs 'ends.nat/breaks-coll-nat))))
    (is (nil? (:ends (defs 'ends.nat/breaks-int-double))))
    (is (nil? (:ends (defs 'ends.nat/bounce-same-col))))
    (is (not (ret? '{n Nat} '(ends.nat/breaks-loop-nat n))))
    (is (not (ret? '{n Nat} '(ends.nat/breaks-nested-nat n))))
    (is (ret? '{v (Vec Int)} '(ends.nat/valid-loop-dec v)))))

(deftest mutual-recursion-propagates-and-preserves-nat-invariants
  (let [forms '[(ns ends.mutual-nat)
                (declare mg mg2 mg-alias g-ping)
                (defn mf [n] (mg n))
                (defn mg [n] (if (zero? n) 0 (mf (dec n))))
                (defn mf2 [a b] (if (pos? a) (mg2 (dec a) -1) 0))
                (defn mg2 [x y] (if (zero? y) 0 (if (pos? x) (mf2 (dec x) y) (mg2 x (dec y)))))
                (defn mf-alias [a b c]
                  (let [z b]
                    (if (pos? a) (mg-alias (dec a) -1 z) 0)))
                (defn mg-alias [x y z]
                  (if (zero? z)
                    0
                    (if (pos? x) (mf-alias (dec x) y z) (mg-alias x y (dec z)))))
                (defn f-ping [i b]
                  (if (< i b) (g-ping (inc i) b) 0))
                (defn g-ping [i b]
                  (if (zero? i) 0 (f-ping (dec i) b)))]
        [defs own] (prover/definitions [['ends.mutual-nat forms]])
        ctx {:defs defs :own own :tenv {} :target 'ends.mutual-nat :allow-vacuous true}
        ret? (fn [types form]
               (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                 (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
    (is (= '[Nat] (:ends (defs 'ends.mutual-nat/mf))))
    (is (= '[Nat] (:ends (defs 'ends.mutual-nat/mg))))
    (is (ret? '{n Nat} '(ends.mutual-nat/mf n)))
    (is (not (ret? '{n Int} '(ends.mutual-nat/mf n))))
    (is (nil? (:ends (defs 'ends.mutual-nat/mf2))))
    (is (nil? (:ends (defs 'ends.mutual-nat/mg2))))
    (is (nil? (:ends (defs 'ends.mutual-nat/mf-alias))))
    (is (nil? (:ends (defs 'ends.mutual-nat/mg-alias))))
    (is (nil? (:ends (defs 'ends.mutual-nat/f-ping))))
    (is (nil? (:ends (defs 'ends.mutual-nat/g-ping))))))

(deftest round2-descent-soundness-regressions
  (testing "climbing bound mutated by a later-column call in the same frame is rejected"
    (let [forms '[(ns ends.round2.climb)
                  (defn f [i k b]
                    (if (< i b)
                      (f (inc i) 1 b)
                      (if (pos? k) (f i (dec k) (inc b)) 0)))
                  (defn ok-earlier-col [k i b]
                    (if (pos? k)
                      (ok-earlier-col (dec k) 0 (inc b))
                      (if (< i b) (ok-earlier-col k (inc i) b) 0)))]
          [defs] (prover/definitions [['ends.round2.climb forms]])]
      (is (nil? (:ends (defs 'ends.round2.climb/f))))
      (is (= '[Nat Nat Nat] (:ends (defs 'ends.round2.climb/ok-earlier-col))))))
  (testing "(count xs) bound resolves through let aliases and rejects non-ref expressions"
    (let [forms '[(ns ends.round2.count-alias)
                  (defn grows-via-alias [i v]
                    (let [xs v]
                      (if (< i (count xs)) (grows-via-alias (inc i) (conj v 0)) 0)))
                  (defn grows-via-expr [i v]
                    (let [xs (conj v 0)]
                      (if (< i (count xs)) (grows-via-expr (inc i) (conj v 0)) 0)))
                  (defn stable-via-alias [i v]
                    (let [xs v]
                      (if (< i (count xs)) (stable-via-alias (inc i) v) 0)))]
          [defs] (prover/definitions [['ends.round2.count-alias forms]])]
      (is (nil? (:ends (defs 'ends.round2.count-alias/grows-via-alias))))
      (is (nil? (:ends (defs 'ends.round2.count-alias/grows-via-expr))))
      (is (= '[Int Any] (:ends (defs 'ends.round2.count-alias/stable-via-alias))))))
  (testing "inexact if-origin cannot establish numeric or integer predicate facts"
    (is (not (check-ok? '(defn f [n] (if (pos-int? (if (vector? n) n 1)) (f (dec n)) 0)))))
    (is (check-ok? '(defn f [n] (if (pos-int? n) (f (dec n)) 0))))
    (is (not (check-ok? '(defn f [n] (if (integer? (if (vector? n) n 1)) (if (pos? n) (f (dec n)) 0) 0)))))
    (is (check-ok? '(defn f [n] (if (integer? n) (if (pos? n) (f (dec n)) 0) 0))))
    (is (not (check-ok? '(defn f [n] (if (nat-int? (if (vector? n) n 1)) (if (zero? n) 0 (f (dec n))) 0)))))
    (is (check-ok? '(defn f [n] (if (nat-int? n) (if (zero? n) 0 (f (dec n))) 0))))
    (is (not (check-ok? '(defn f [^Int n] (if (> (if (vector? n) n 1) 0) (f (dec n)) 0)))))
    (is (check-ok? '(defn f [^Int n] (if (> n 0) (f (dec n)) 0))))
    (let [forms '[(ns ends.round2.inexact)
                  (defn bad-integer [n]
                    (if (integer? (if (vector? n) n 1))
                      (if (pos? n) (bad-integer (dec n)) 0)
                      0))
                  (defn bad-gt [n]
                    (if (> (if (vector? n) n 1) 0) (bad-gt (dec n)) 0))]
          [defs own] (prover/definitions [['ends.round2.inexact forms]])
          ctx {:defs defs :own own :tenv {} :target 'ends.round2.inexact :allow-vacuous true}
          ret? (fn [types form]
                 (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                   (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
      (is (nil? (:ends (defs 'ends.round2.inexact/bad-gt))))
      (is (= '[Int] (:ends (defs 'ends.round2.inexact/bad-integer))))
      (doseq [nm '[bad-integer bad-gt]]
        (let [q (symbol "ends.round2.inexact" (name nm))]
          (is (not= '[Any] (:ends (defs q))) (str nm " must not accept Any (e.g. 1.0e30)"))
          (is (not (ret? '{n Any} (list q 'n))) (str nm " must not return on Any"))))))
  (testing "defn-level recur in mutual recursion participates in group checks and Nat preservation"
    (let [forms '[(ns ends.round2.mutual-recur)
                  (declare g-cyc g-nat g-lex)
                  (defn f-cyc [i]
                    (if (< i 1) (recur (inc i)) (g-cyc i)))
                  (defn g-cyc [i]
                    (if (pos? i) (f-cyc (dec i)) 0))
                  (defn f-nat [a b]
                    (if (pos? a) (recur (dec a) -1) (g-nat a b)))
                  (defn g-nat [x y]
                    (if (zero? y)
                      0
                      (if (pos? x) (f-nat (dec x) y) (g-nat x (dec y)))))
                  (defn f-lex [x y]
                    (if (pos? y)
                      (recur x (dec y))
                      (if (pos? x) (g-lex (dec x)) 0)))
                  (defn g-lex [x]
                    (if (pos? x) (f-lex x 5) 0))]
          [defs] (prover/definitions [['ends.round2.mutual-recur forms]])]
      (is (nil? (:ends (defs 'ends.round2.mutual-recur/f-cyc))))
      (is (nil? (:ends (defs 'ends.round2.mutual-recur/g-cyc))))
      (is (nil? (:ends (defs 'ends.round2.mutual-recur/f-nat))))
      (is (nil? (:ends (defs 'ends.round2.mutual-recur/g-nat))))
      (is (= '[Int Int] (:ends (defs 'ends.round2.mutual-recur/f-lex))))
      (is (= '[Int] (:ends (defs 'ends.round2.mutual-recur/g-lex)))))))

(deftest round3-descent-and-const-def-regressions
  (testing "inexact coerced origin cannot satisfy unchanged earlier-column or climbing-bound checks"
    (is (not (check-ok? '(defn f [^Int n ^Int k]
                           (if (pos? n)
                             (f (dec n) 1)
                             (if (pos? k)
                               (f (if (vector? n) n 1) (dec k))
                               0))))))
    (is (not (check-ok? '(defn f [^Nat i ^Nat b]
                           (if (< i b)
                             (f (inc i) (if (vector? b) b (inc b)))
                             0)))))
    (let [forms '[(ns ends.round3.coerced)
                  (defn f [n k]
                    (if (pos? n)
                      (f (dec n) 1)
                      (if (pos? k) (f (if (vector? n) n 1) (dec k)) 0)))
                  (defn climb-coerced [i b]
                    (if (< i b) (climb-coerced (inc i) (if (vector? b) b (inc b))) 0))]
          [defs] (prover/definitions [['ends.round3.coerced forms]])]
      (is (nil? (:ends (defs 'ends.round3.coerced/f))))
      (is (nil? (:ends (defs 'ends.round3.coerced/climb-coerced))))))
  (testing "climbing bounds accept enclosing outer bindings and reject inner loop/let bounds"
    (is (not (check-ok? '(defn f [^Nat i]
                           (loop [b (inc i)]
                             (if (< i b) (f (inc i)) 0))))))
    (is (not (check-ok? '(defn f [^Nat i]
                           (let [b (inc i)]
                             (if (< i b) (f (inc i)) 0))))))
    (is (not (check-ok? '(defn f []
                           (loop [i 0]
                             (loop [b (inc i)]
                               (if (< i b) (f) 0)))))))
    (is (not (check-ok? '(defn f [^Nat i]
                           (loop [xs (vec (range (inc i)))]
                             (if (< i (count xs)) (f (inc i)) 0))))))
    (is (check-ok? '(defn f [^Nat n]
                      (loop [i 0]
                        (if (< i n) (recur (inc i)) 0)))))
    (is (check-ok? '(defn f [^Nat n]
                      (let [limit n]
                        (loop [i 0]
                          (if (< i limit) (recur (inc i)) 0))))))
    (is (check-ok? '(defn f [^Nat n]
                      (loop [b n]
                        (loop [i 0]
                          (if (< i b) (recur (inc i)) 0))))))
    (let [forms '[(ns ends.round3.outer)
                  (defn inner-loop-bound [i]
                    (loop [b (inc i)]
                      (if (< i b) (inner-loop-bound (inc i)) 0)))
                  (defn outer-param-bound [n]
                    (loop [i 0]
                      (if (< i n) (recur (inc i)) 0)))]
          [defs own] (prover/definitions [['ends.round3.outer forms]])
          ctx {:defs defs :own own :tenv {} :target 'ends.round3.outer :allow-vacuous true}
          ret? (fn [types form]
                 (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                   (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
      (is (nil? (:ends (defs 'ends.round3.outer/inner-loop-bound))))
      (is (not (ret? '{i Nat} '(ends.round3.outer/inner-loop-bound i))))
      (is (ret? '{n Nat} '(ends.round3.outer/outer-param-bound n)))))
  (testing "variadic = and == (>2 args) do not derive negative nonzero facts"
    (is (not (check-ok? '(defn f [^Nat n] (if (= n 0 1) 0 (f (dec n)))))))
    (is (not (check-ok? '(defn f [^Nat n] (if (== n 0 1) 0 (f (dec n)))))))
    (is (check-ok? '(defn f [^Nat n] (if (= n 0) 0 (f (dec n))))))
    (is (check-ok? '(defn f [^Nat n] (if (== n 0) 0 (f (dec n))))))
    (let [forms '[(ns ends.round3.variadic-eq)
                  (defn eq3 [n] (if (= n 0 1) 0 (eq3 (dec n))))
                  (defn num-eq3 [n] (if (== n 0 1) 0 (num-eq3 (dec n))))]
          [defs] (prover/definitions [['ends.round3.variadic-eq forms]])]
      (is (nil? (:ends (defs 'ends.round3.variadic-eq/eq3))))
      (is (nil? (:ends (defs 'ends.round3.variadic-eq/num-eq3))))))
  (testing "top-level non-dynamic constant integer defs work in loop/descent unless shadowed or dynamic"
    (is (book-ok? '[(def max-digits 11)
                    (defn encode [n]
                      (loop [fuel max-digits, x n]
                        (if (and (pos? fuel) (pos? x))
                          (recur (dec fuel) (quot x 62))
                          x)))]))
    (is (book-ok? '[(def max-digits 11)
                    (defn climb [^Nat i]
                      (if (< i max-digits) (climb (inc i)) 0))]))
    (is (not (book-ok? '[(def k 10)
                         (defn f [k]
                           (if (pos? k) (f (dec k)) 0))])))
    (is (not (book-ok? '[(def ^:dynamic *limit* 11)
                         (defn f [n]
                           (loop [fuel *limit*, x n]
                             (if (and (pos? fuel) (pos? x))
                               (recur (dec fuel) (quot x 62))
                               x)))])))))

(deftest named-fn-constant-shadowing-and-nonnil-rest-regressions
  (testing "named local fn does not treat a top-level constant def as constant when shadowed by an enclosing local"
    (is (not (book-ok? '[(def k 1)
                         (defn f [k]
                           ((fn g []
                              (loop [fuel k]
                                (if (zero? fuel) 0 (recur (dec fuel)))))))])))
    (is (not (book-ok? '[(def k 1)
                         (defn f [k]
                           ((fn g [^Nat i]
                              (if (< i k) (g (inc i)) 0))
                            0))])))
    (is (not (book-ok? '[(def k 1)
                         (defn f [x]
                           (let [k x]
                             ((fn g []
                                (loop [fuel k]
                                  (if (zero? fuel) 0 (recur (dec fuel))))))))])))
    (is (not (book-ok? '[(def k 1)
                         (defn f [x]
                           ((fn outer [k]
                              ((fn inner []
                                 (loop [fuel k]
                                   (if (zero? fuel) 0 (recur (dec fuel)))))))
                            x))])))
    (is (book-ok? '[(def k 10)
                    (defn f [x]
                      ((fn g [^Nat i]
                         (if (< i k) (g (inc i)) x))
                       0))])))
  (testing "non-nil rest/drop/nthrest never proves parent non-empty or non-nil"
    (is (not (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (rest xs)) (f (rest xs)) 0)))))
    (is (not (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (drop 1 xs)) (f (rest xs)) 0)))))
    (is (not (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (nthrest xs 1)) (f (rest xs)) 0)))))
    (is (not (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (rest xs)) (f (next xs)) 0)))))
    (is (not (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (rest (first xs))) (f (rest xs)) 0)))))
    (is (check-ok? '(defn f [^{:tag (List Any)} xs] (if (seq (rest xs)) (f (rest xs)) 0))))
    (is (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (first (rest xs))) (f (rest xs)) 0))))
    (is (check-ok? '(defn f [^{:tag (List Any)} xs] (if (some? (next xs)) (f (next xs)) 0))))
    (let [forms '[(ns ends.round4.some-rest)
                  (defn some-rest [xs] (if (some? (rest xs)) (some-rest (rest xs)) 0))
                  (defn some-drop [xs] (if (some? (drop 1 xs)) (some-drop (rest xs)) 0))
                  (defn some-rest-next [xs] (if (some? (rest xs)) (some-rest-next (next xs)) 0))
                  (defn some-rest-first [xs] (if (some? (rest (first xs))) (some-rest-first (rest xs)) 0))
                  (defn seq-rest [xs] (if (seq (rest xs)) (seq-rest (rest xs)) 0))
                  (defn some-first-rest [xs] (if (some? (first (rest xs))) (some-first-rest (rest xs)) 0))
                  (defn some-next [xs] (if (some? (next xs)) (some-next (next xs)) 0))]
          [defs own] (prover/definitions [['ends.round4.some-rest forms]])
          ctx {:defs defs :own own :tenv {} :target 'ends.round4.some-rest :allow-vacuous true}
          ret? (fn [types form]
                 (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                   (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
      (doseq [nm '[some-rest some-drop some-rest-next some-rest-first]]
        (let [q (symbol "ends.round4.some-rest" (name nm))]
          (is (nil? (:ends (defs q))) (str nm " must not get :ends"))
          (is (not (ret? '{xs (Vec Nat)} (list q 'xs))) (str nm " must not return"))))
      (doseq [nm '[seq-rest some-first-rest some-next]]
        (let [q (symbol "ends.round4.some-rest" (name nm))]
          (is (= '[Any] (:ends (defs q))) (str nm " should end"))
          (is (ret? '{xs (Vec Nat)} (list q 'xs)) (str nm " should return")))))))

(deftest inexact-branch-merge-never-derives-nonnil-place-facts
  (is (not (check-ok? '(defn f [x]
                         (if (some? (if (nil? x) (rest x) x))
                           (f (first x))
                           0)))))
  (let [forms '[(ns ends.inexact-place)
                (defn f [x]
                  (if (some? (if (nil? x) (rest x) x))
                    (f (first x))
                    0))]
        [defs own] (prover/definitions [['ends.inexact-place forms]])
        ctx {:defs defs :own own :tenv {} :target 'ends.inexact-place :allow-vacuous true}
        g (first (:goals (sc/goal (tr/context own) '[x] '(= 0 (ends.inexact-place/f x)))))]
    (is (nil? (:ends (defs 'ends.inexact-place/f))))
    (is (not (returns/goal-returns? (rw/context (assoc ctx :types '{x Any} :fuel 100000)) #{} g)))))

(deftest nested-named-fns-shadow-captured-core-names
  (is (not (check-ok? '(defn f [dec]
                         ((fn g [^Nat n] (if (pos? n) (g (dec n)) 0)) 1)))))
  (is (not (check-ok? '(defn f [rest]
                         ((fn g [^{:tag (List Any)} xs] (if (seq xs) (g (rest xs)) 0)) [1])))))
  (is (not (check-ok? '(defn f [pos?]
                         ((fn g [^Nat n] (if (pos? n) (g (dec n)) 0)) 1)))))
  (is (check-ok? '(defn f [x]
                    ((fn g [^Nat n] (if (pos? n) (g (dec n)) x)) 1)))))

(deftest finiteness-preservation-across-rebindings-and-deep-calls
  (testing "rebindings to infinite collections break finiteness across loop, defn, let-alias, and mutual calls"
    (is (not (check-ok? '(defn f []
                           (loop [n 1 xs []]
                             (if (pos? n)
                               (recur (dec n) (repeat 1))
                               (if (seq xs) (recur n (rest xs)) 0)))))))
    (is (not (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                           (if (pos? n)
                             (f (dec n) (range))
                             (if (seq xs) (f n (rest xs)) 0))))))
    (is (not (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                           (if (pos? n)
                             (f (dec n) (repeat 1))
                             (if (seq xs) (f n (rest xs)) 0))))))
    (is (not (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                           (let [ys xs]
                             (if (pos? n)
                               (f (dec n) (repeat 1))
                               (loop [cur ys]
                                 (if (seq cur) (recur (rest cur)) 0))))))))
    (is (not (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                           (if (pos? n)
                             (f (dec n) (conj xs (repeat 1)))
                             (loop [cur (first xs)]
                               (if (seq cur) (recur (rest cur)) 0)))))))
    (is (not (check-ok? '(defn f []
                           (let [m {:xs (repeat 1)}]
                             (loop [cur (:xs m)]
                               (if (seq cur) (recur (rest cur)) 0)))))))
    (is (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                      (if (pos? n)
                        (f (dec n) (conj (vec xs) n))
                        (if (seq xs) (f n (rest xs)) 0)))))
    (is (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                      (if (pos? n)
                        (f (dec n) (repeat 3 1))
                        (if (seq xs) (f n (rest xs)) 0)))))
    (is (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                      (if (pos? n)
                        (f (dec n) (range n))
                        (if (seq xs) (f n (rest xs)) 0))))))
  (testing "keep is only shallow-finite and unary min/max require deep-finite operands"
    (is (not (check-ok? '(defn f []
                           (loop [xs (first (keep (fn [x] (repeat x)) [1]))]
                             (if (seq xs) (recur (rest xs)) 0))))))
    (is (check-ok? '(defn f [^{:tag (List Any)} xs]
                      (loop [cur (keep identity xs)]
                        (if (seq cur) (recur (rest cur)) 0)))))
    (is (not (check-ok? '(defn f []
                           (loop [xs (first [(min (repeat 1))])]
                             (if (seq xs) (recur (rest xs)) 0))))))
    (is (not (check-ok? '(defn f []
                           (loop [xs (first [(max (repeat 1))])]
                             (if (seq xs) (recur (rest xs)) 0))))))
    (is (check-ok? '(defn f [^Nat n]
                      (loop [xs (first [(min [n])])]
                        (if (seq xs) (recur (rest xs)) 0)))))
    (is (check-ok? '(defn f [a b]
                      (loop [xs (first [[(min a b)]])]
                        (if (seq xs) (recur (rest xs)) 0)))))
    (is (check-ok? '(defn f [a b]
                      (loop [xs (first [[(max a b)]])]
                        (if (seq xs) (recur (rest xs)) 0))))))
  (testing "prover return-checking rejects infinite rebindings, keep-repeat, and unary min/max of repeat"
    (let [forms '[(ns ends.finite)
                  (declare mg)
                  (defn loop-repeat []
                    (loop [n 1 xs []]
                      (if (pos? n)
                        (recur (dec n) (repeat 1))
                        (if (seq xs) (recur n (rest xs)) 0))))
                  (defn keep-repeat []
                    (loop [xs (first (keep (fn [x] (repeat x)) [1]))]
                      (if (seq xs) (recur (rest xs)) 0)))
                  (defn unary-min-repeat []
                    (loop [xs (first [(min (repeat 1))])]
                      (if (seq xs) (recur (rest xs)) 0)))
                  (defn unary-max-repeat []
                    (loop [xs (first [(max (repeat 1))])]
                      (if (seq xs) (recur (rest xs)) 0)))
                  (defn defn-range [n xs]
                    (if (pos? n)
                      (defn-range (dec n) (range))
                      (if (seq xs) (defn-range n (rest xs)) 0)))
                  (defn defn-repeat [n xs]
                    (if (pos? n)
                      (defn-repeat (dec n) (repeat 1))
                      (if (seq xs) (defn-repeat n (rest xs)) 0)))
                  (defn mf [n xs]
                    (if (pos? n)
                      (mg (dec n) (repeat 1))
                      (if (seq xs) (mf n (rest xs)) 0)))
                  (defn mg [n xs]
                    (if (seq xs) (mf n (rest xs)) 0))
                  (defn finite-ok [n xs]
                    (if (pos? n)
                      (finite-ok (dec n) (repeat 3 1))
                      (if (seq xs) (finite-ok n (rest xs)) 0)))]
          [defs own] (prover/definitions [['ends.finite forms]])
          ctx {:defs defs :own own :tenv {} :target 'ends.finite :allow-vacuous true}
          ret? (fn [types form]
                 (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                   (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
      (doseq [nm '[loop-repeat keep-repeat unary-min-repeat unary-max-repeat]]
        (is (not (ret? '{} (list (symbol "ends.finite" (name nm)))))
            (str nm " must not return")))
      (doseq [nm '[defn-range defn-repeat mf mg]]
        (let [q (symbol "ends.finite" (name nm))]
          (is (nil? (:ends (defs q))) (str nm " must not get :ends"))
          (is (not (ret? '{n Nat xs (Vec Nat)} (list q 'n 'xs))) (str nm " must not return"))))
      (is (= '[Int Any] (:ends (defs 'ends.finite/finite-ok))))
      (is (ret? '{n Nat xs (Vec Nat)} '(ends.finite/finite-ok n xs))))))

(defn- standalone-ok?
  "Does writ.book/check-standalone accept `form` under full descent checking?"
  [form]
  (try (binding [ck/*affine* false ck/*descend-all* true]
         (book/check-standalone form)
         true)
       (catch clojure.lang.ExceptionInfo _ false)))

(deftest inexact-branch-merges-only-propagate-sound-nonnil-and-nonempty-facts
  (testing "branch merge with rest does not establish :nonnil on column"
    (is (not (check-ok? '(defn f [x]
                           (if (some? (if (nil? x) (rest x) x))
                             (f (first x))
                             0))))))
  (testing "pos-int? on tag-read branch merge does not establish :int or :pos on column"
    (is (not (check-ok? '(defn f [n]
                           (if (pos-int? (if (vector? n) (first n) n))
                             (f (dec n))
                             0))))))
  (testing "seq on branch merge with rest soundly establishes :nonempty on finite column"
    (is (check-ok? '(defn f [^{:tag (List Any)} xs]
                      (if (seq (if (nil? xs) (rest xs) xs))
                        (f (rest xs))
                        0))))))

(deftest external-qualified-refs-never-inherit-local-finiteness-or-equality
  (testing "qualified external other/xs does not inherit local xs finiteness"
    (is (not (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                           (if (pos? n)
                             (f (dec n) other/xs)
                             (if (seq xs) (f n (rest xs)) 0))))))
    (is (not (check-ok? '(defn f [^Nat n ^{:tag (List Any)} xs]
                           (if (pos? n)
                             (f (dec n) (first other/xs))
                             (if (seq xs) (f n (rest xs)) 0)))))))
  (testing "qualified external other/x is not treated as unchanged param x in mutual recursion"
    (is (not (book-ok? '[(ns demo.mutual-qual)
                         (declare g)
                         (defn ^{:writ/descend true} f [^Nat x]
                           (g other/x))
                         (defn ^{:writ/descend true} g [^Nat x]
                           (if (pos? x) (f (dec x)) 0))])))))

(deftest normalize-names-preserves-shadowed-same-ns-globals
  (testing "book checks keep shadowed same-ns globals distinct from local params and let binders"
    (is (not (book-ok? '[(ns demo.shadow)
                         (def x 2)
                         (defn ^{:writ/descend true} f [^Nat x]
                           (if (pos? x) (f (dec demo.shadow/x)) 0))])))
    (is (not (book-ok? '[(ns demo.shadow-alias
                           (:require [demo.shadow-alias :as d]))
                         (def x 2)
                         (defn ^{:writ/descend true} f [^Nat x]
                           (if (pos? x) (f (dec d/x)) 0))])))
    (is (not (book-ok? '[(ns demo.shadow-let)
                         (def x 2)
                         (defn ^{:writ/descend true} f [^Nat n]
                           (let [x n]
                             (if (pos? x) (f (dec demo.shadow-let/x)) 0)))]))))
  (testing "book checks still catch self-calls via same-ns qualified name when local shadows fn name"
    (is (not (book-ok? '[(ns demo.self-shadow)
                         (defn ^{:writ/descend true} f [f]
                           (demo.self-shadow/f f))])))
    (is (not (book-ok? '[(ns demo.self-let-shadow)
                         (defn ^{:writ/descend true} f [^Nat x]
                           (let [f 1]
                             (demo.self-let-shadow/f x)))])))
    (is (book-ok? '[(ns demo.self-shadow-ok)
                    (defn ^{:writ/descend true} f [^Nat f]
                      (if (pos? f) (demo.self-shadow-ok/f (dec f)) 0))])))
  (testing "standalone checks preserve shadowed same-ns globals and still check self-calls"
    (let [cur (name (ns-name *ns*))
          qx (symbol cur "x")
          qf (symbol cur "f")]
      (is (not (standalone-ok?
                (list 'defn 'f '[^Nat x]
                      (list 'if '(pos? x) (list 'f (list 'dec qx)) 0)))))
      (is (not (standalone-ok?
                (list 'defn 'f '[f] (list qf 'f)))))
      (is (standalone-ok?
           (list 'defn 'f '[^Nat f]
                 (list 'if '(pos? f) (list qf '(dec f)) 0)))))))
