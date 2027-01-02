(ns writ.prove-ends-test
  "A call of a recursive fn returns only where the fn is shown to end.  A
  law proved says it holds or its code gives no value, so one whose lemma
  loops at an input says nothing there: beside each loop, the false law
  that reading the lemma there would prove."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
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
                (defn big-int [n] (if (> n 100000000000000000000N) (big-int (dec n)) 0))]
        [defs] (prover/definitions [['ends.big forms]])]
    (is (= '[Any] (:ends (defs 'ends.big/big-long))))
    (is (= '[Any] (:ends (defs 'ends.big/big-int))))))

(deftest breaking-a-nat-invariant-rejects-zero-guarded-descent
  (let [forms '[(ns ends.nat)
                (defn breaks-nat [j i]
                  (if (pos? j)
                    (breaks-nat (dec j) -1)
                    (if (zero? i) 0 (breaks-nat j (dec i)))))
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
                (defn valid-loop-dec [v]
                  (loop [xs v n 0]
                    (if (empty? xs) n (recur (rest xs) (dec n)))))]
        [defs own] (prover/definitions [['ends.nat forms]])
        ctx {:defs defs :own own :tenv {} :target 'ends.nat :allow-vacuous true}
        ret? (fn [types form]
               (let [g (first (:goals (sc/goal (tr/context own) (vec (keys types)) (list '= 0 form))))]
                 (returns/goal-returns? (rw/context (assoc ctx :types types :fuel 100000)) #{} g)))]
    (is (nil? (:ends (defs 'ends.nat/breaks-nat))))
    (is (nil? (:ends (defs 'ends.nat/breaks-coll-nat))))
    (is (not (ret? '{n Nat} '(ends.nat/breaks-loop-nat n))))
    (is (not (ret? '{n Nat} '(ends.nat/breaks-nested-nat n))))
    (is (ret? '{v (Vec Int)} '(ends.nat/valid-loop-dec v)))))

(deftest mutual-recursion-propagates-and-preserves-nat-invariants
  (let [forms '[(ns ends.mutual-nat)
                (declare mg mg2)
                (defn mf [n] (mg n))
                (defn mg [n] (if (zero? n) 0 (mf (dec n))))
                (defn mf2 [a b] (if (pos? a) (mg2 (dec a) -1) 0))
                (defn mg2 [x y] (if (zero? y) 0 (if (pos? x) (mf2 (dec x) y) (mg2 x (dec y)))))]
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
    (is (nil? (:ends (defs 'ends.mutual-nat/mg2))))))
