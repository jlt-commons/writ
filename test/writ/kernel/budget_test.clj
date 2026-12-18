(ns writ.kernel.budget-test
  "writ-3b9: heartbeats count the work of a traversal in proportion to the size of the term, as
  Lean's (allocation-counted) maxHeartbeats does, so a check over large terms stops at the
  same point on any machine rather than at the wall-clock safety stop."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.budget :as b]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]
            [writ.kernel.init-env :as init]
            [writ.lean.config :as config]
            [writ.lean.expr :as le]))

(defn- c [s] (e/const (n/from-string s) []))

(defn- big
  "A term of about 2k nodes holding loose bound variable 0 in each of its k leaves: a
  balanced tree of applications, each leaf a distinct application so no two subterms are
  shared (a traversal walks every node)."
  [k]
  (letfn [(go [lo hi]
            (if (= 1 (- hi lo))
              (e/app (e/app (c "f") (e/nat-lit lo)) (e/bvar 0))
              (let [mid (quot (+ lo hi) 2)] (e/app (go lo mid) (go mid hi)))))]
    (go 0 k)))

(defn- spent
  "[outcome heartbeats-spent] of f under a budget of n: outcome nil, or the :kernel/error of
  what it threw."
  [n f]
  (let [hb (volatile! n)]
    [(binding [b/*heartbeats* hb]
       (try (f) nil (catch clojure.lang.ExceptionInfo t (:kernel/error (ex-data t)))))
     (- n @hb)]))

(deftest a-traversal-spends-heartbeats-in-proportion-to-its-term
  (let [small (big 4), t1 (big 4000), t2 (big 8000), v (c "x")]
    (testing "a small term spends none: its step's heartbeat is enough"
      (is (= [nil 0] (spent 1000000 #(e/instantiate1 small v)))))
    (testing "a large term spends heartbeats, twice as many for twice the size"
      (let [[r1 n1] (spent 1000000 #(e/instantiate1 t1 v))
            [r2 n2] (spent 1000000 #(e/instantiate1 t2 v))]
        (is (nil? r1)) (is (nil? r2))
        (is (pos? n1))
        (is (<= (* 2 n1) n2 (+ (* 2 n1) 2)) [n1 n2])))
    (testing "the other traversals are charged too"
      (let [fv (e/fvar 7)
            closed (e/instantiate1 t1 fv)
            ;; equal to closed but not identical, so a comparison walks both
            rebuilt (e/instantiate1 t1 fv)
            u (n/from-string "u")
            poly (e/instantiate1 t1 (e/sort (l/param u)))]
        (is (pos? (second (spent 1000000 #(e/abstract1 closed 7)))) "abstraction")
        (is (pos? (second (spent 1000000 #(e/lift t1 3)))) "lifting")
        (is (pos? (second (spent 1000000 #(e/instantiate-lparams poly {u l/zero})))) "universe instantiation")
        (is (pos? (second (spent 1000000 #(e/equal? closed rebuilt false)))) "equality")))
    (testing "the same traversal spends the same heartbeats every time"
      (is (= (spent 1000000 #(e/instantiate1 t2 v)) (spent 1000000 #(e/instantiate1 t2 v)))))
    (testing "with no budget bound nothing is counted and nothing throws"
      (is (= (e/instantiate1 t1 v) (e/instantiate1 t1 v))))))

(deftest a-large-traversal-past-the-budget-stops
  (let [t (big 8000), v (c "x")
        [_ n] (spent 1000000 #(e/instantiate1 t v))]
    (testing "a budget smaller than one traversal's charge stops it, at once and every time"
      (is (= [:heartbeats n] (spent 1 #(e/instantiate1 t v)) (spent 1 #(e/instantiate1 t v)))))
    (testing "the meta layer's traversals spend the same budget, and stop as a budget stop"
      (let [hb (config/heartbeats-left 1)
            stop (config/with-limits hb nil
                   (try (le/instantiate1 t v) nil (catch clojure.lang.ExceptionInfo x x)))]
        (is (= :heartbeats (config/stop-limit stop)))
        (is (config/budget-error? stop))))
    (testing "a kernel check over a large term stops at the same count, whatever the clock says"
      (let [chain (reduce (fn [x _] (e/app (c "Nat.succ") x)) (e/nat-lit 0) (range 20000))
            ;; Init is admitted outside the budget, as a law's session base is (off the clock)
            env @init/env
            check #(tc/check (tc/mk-tc env) (e/app (e/lam "x" (c "Nat") (e/bvar 0) :default) chain))
            [r m] (spent 100000000 check)]
        (is (nil? r))
        (is (= :heartbeats (first (spent (dec m) check))))
        (is (= (spent (dec m) check) (spent (dec m) check)))))))
