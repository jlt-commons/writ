(ns writ.prove-lazy-test
  "A lazy seq that throws where it is read does not throw where it stands:
  filter, keep, take and drop test an element only once it is asked for.
  Laws a proof may not close by a throw no one reached, and, beside them,
  laws of the same seqs, read, which are still proved."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.prove :as prover]
            [writ.prove.returns :as returns]
            [writ.prove.rewrite :as rw]))

(def ^:private fns
  "unread never reads s, which no unfolding of it shows."
  '[(ns writ.prove-lazy-test.fns)
    (defn unread [s m] (if (< 0 m) (unread s (dec m)) false))])

(def ^:private host
  "The same fns, to run."
  (binding [*ns* (create-ns 'writ.prove-lazy-test.fns)]
    (refer 'clojure.core)
    (doseq [form (rest fns)] (eval form))
    *ns*))

(def ^:private known
  (let [[defs own] (prover/definitions [['writ.prove-lazy-test.fns fns]])]
    {:defs defs :own own :tenv {} :target 'writ.prove-lazy-test.fns :allow-vacuous true}))

(defn- qualified [body]
  (walk/postwalk #(if (= 'unread %) 'writ.prove-lazy-test.fns/unread %) body))

(defn- proved? [bs body]
  (boolean (:proved (prover/prove-law
                      (assoc known :prop (reduce (fn [acc [x t]] (list 'forall [x t] acc)) (qualified body)
                                                 (reverse (partition 2 bs))))))))

(defn- value-at
  "Law body's value with its variables bound as at says."
  [body at]
  (let [vs (vec (keys at))
        body (walk/postwalk #(if (and (seq? %) (= '=> (first %))) (list 'if (second %) (nth % 2) true) %)
                            (qualified body))]
    (boolean (apply (eval (list 'fn vs body)) (map at vs)))))

(defn- refused [laws]
  (doseq [[bs body at] laws]
    (is (false? (value-at body at)) (pr-str body))
    (is (not (proved? bs body)) (pr-str body))))

(deftest a-throw-in-a-seq-no-one-reads-closes-nothing
  (refused
    '[[[m Nat] (unread (filter (fn [x] (= 1 (nth [] 0))) [1]) m) {m 0}]
      [[m Nat] (unread (remove (fn [x] (= 1 (nth [] 0))) [1]) m) {m 0}]
      [[m Nat] (unread (keep (fn [x] (nth [] 0)) [1]) m) {m 0}]
      [[m Nat] (unread (take (nth [nil] 0) (list 1)) m) {m 0}]
      [[w (Vec Int) m Nat] (=> (empty? w) (unread (filter (fn [x] (= 1 (nth w 0))) [1]) m)) {w [] m 0}]
      [[w (Vec Int) m Nat] (=> (empty? w) (unread (remove (fn [x] (= 1 (nth w 0))) [1]) m)) {w [] m 0}]
      [[w (Vec Int) m Nat] (=> (empty? w) (unread (keep (fn [x] (nth w 0)) [1]) m)) {w [] m 0}]]))

(deftest nor-does-one-in-a-lazy-seq-of-it
  (refused
    '[[[m Nat] (unread (filter odd? (filter (fn [x] (= 1 (nth [] 0))) [1])) m) {m 0}]
      [[m Nat] (unread (map inc (filter (fn [x] (= 1 (nth [] 0))) [1])) m) {m 0}]
      [[m Nat] (unread (take 1 (keep (fn [x] (nth [] 0)) [1])) m) {m 0}]
      [[m Nat] (unread (cons 1 (filter (fn [x] (= 1 (nth [] 0))) [1])) m) {m 0}]
      [[m Nat] (unread [(filter (fn [x] (= 1 (nth [] 0))) [1])] m) {m 0}]]))

(deftest a-test-no-one-ran-closes-no-guarded-case
  ;; at w [] and v [0] the filter would read (nth [] 0), and is not read:
  ;; the law returns false, and only at v [] does it throw
  (let [law (fn [c] (list 'if c true
                          '(if (= 0 (count v))
                             (<= (nth w 0) (+ (nth w 0) (dec (count w))))
                             (if (= 1 (count v)) (< 0 (count w)) true))))
        bs '[w (Vec Int) v (Vec Int) m Nat]]
    (refused [[bs (law '(unread (filter (fn [x] (= 1 (nth w 0))) [1]) m)) '{w [] v [0] m 0}]])
    (is (proved? bs (law '(= 1 (nth w 0)))) "read first, it throws at every w [] there is")))

(deftest the-longer-of-two-seqs-mapped-together-is-not-read-to-its-end
  (refused
    '[[[a Int] (= 7 (count (map vector (list a) (filter (fn [x] (if (< x 3) true (nth [] 0))) (list 1 2 3))))) {a 0}]])
  (is (proved? '[v (Vec Int) w (Vec Int)] '(<= (count (map vector v w)) (count v)))))

(deftest a-seq-that-is-read-is-opened-as-it-was
  (doseq [[bs body] '[[[v (Vec Int)] (<= (count (filter pos? v)) (count v))]
                      [[v (Vec Int)] (every? pos? (filter pos? v))]
                      [[a Int v (Vec Int)] (= (filter pos? (cons a v))
                                              (if (pos? a) (cons a (filter pos? v)) (filter pos? v)))]
                      [[w (Vec Int)] (<= (count (filter (fn [x] (= 1 (nth w 0))) [1])) 1)]
                      [[w (Vec Int)] (<= (count (filter odd? (filter (fn [x] (= 1 (nth w 0))) [1]))) 1)]
                      [[n Nat] (<= (count (take n [1 2])) 2)]
                      [[n Nat] (= (count (drop n [1 2])) (max 0 (- 2 n)))]
                      ;; read, it throws, and the law is about where it returns
                      [[a Int] (= 7 (count (filter (fn [x] (= 1 (nth [] 0))) [a])))]]]
    (is (proved? bs body) (pr-str body))))

(deftest what-a-lazy-seq-tests-has-not-run
  (let [ctx (rw/context {:types '{w (Vec Int)}})
        test '[:call = [:lit 1] [:call nth w [:lit 0]]]
        s [:call 'filter [:fn '[x] test] [:sq [:econs [:lit 1] [:enil]]]]
        ran #(returns/ran (rw/normalize ctx %))]
    (is (not (contains? (ran [:app 'unread s 'm]) '[:call nth w [:lit 0]])))
    (is (contains? (ran [:call '= [:call 'count s] 'm]) '[:call nth w [:lit 0]]) "counted, it has")))
