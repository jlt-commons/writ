(ns writ.lean.clj-model-arities-test
  "Multi-arity fns in the kernel route: a call goes to the arity its argument
  count names, so a short arity calling a long one is an ordinary call, and
  only arities that call each other both ways are a recursion."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.state :as state]
            [writ.spec-demo.kernel-arities]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-arities)
(defn- f [s] (symbol (str K) (str s)))

(defn- check [law prop]
  (kl/ensure-session!)
  (kl/check-law K law prop {} {:budget-ms 600000}))

(defn- records
  "{[var-name arity-index] record} of the modelled arities of K's fns, in env `e` (default the
   session's)."
  ([] (records @state/lean-env))
  ([e]
   (into {} (for [[[q i] r] (env/get-extension e :clj-model-vars {})
                 :when (and (string? q) (.startsWith ^String q (str K "/")))]
              [[(symbol (subs q (inc (count (str K))))) i] r]))))

(defn- check-seen
  "check's outcome and the env the law's script started in: a law not checked commits nothing
   to the session, so what it modelled is seen only there."
  [law prop]
  (let [seen (atom nil)
        refuse @#'kl/refuse-recursive-data!
        r (with-redefs-fn {#'kl/refuse-recursive-data! (fn [n] (reset! seen @state/lean-env) (refuse n))}
            #(check law prop))]
    [r @seen]))

(deftest a-short-arity-calling-a-long-one-is-no-recursion
  (let [r (check 'defaults (list 'forall '[x Int] (list '= (list (f 'clamp) 'x) (list (f 'clamp) 'x 0 10))))]
    (is (= :checked (:kernel r)) (pr-str r)))
  (testing "each arity is its own definition, neither one recursive"
    (let [rs (records)]
      (is (= [false false] [(:recursive? (rs '[clamp 0])) (:recursive? (rs '[clamp 1]))]) (pr-str rs))))
  (is (= :checked (:kernel (check 'band (list 'forall '[x Int] (list '<= 0 (list (f 'clamp) 'x) 10))))))
  (is (= :checked (:kernel (check 'long (list 'forall '[x Int lo Int hi Int]
                                              (list '=> '(<= lo hi) (list '<= 'lo (list (f 'clamp) 'x 'lo 'hi) 'hi))))))))

(deftest a-law-naming-an-arity-calls-the-fn-with-that-many-arguments
  (testing "`clamp%1` in a law is `clamp` called with one argument, as the tester reads it"
    (is (= :checked (:kernel (check 'named (list 'forall '[x Int] (list '= (list (f 'clamp%1) 'x) (list (f 'clamp) 'x 0 10)))))))
    (is (= :not-checked (:kernel (check 'named-wrong (list 'forall '[x Int] (list '= 10 (list (f 'clamp%1) 'x)))))))))

(deftest a-wrong-value-from-the-short-arity-is-not-checked
  (doseq [prop [(list 'forall '[x Int] (list '= (list (f 'clamp) 'x) (list (f 'clamp) 'x 0 9)))
                (list 'forall '[x Int] (list '<= 1 (list (f 'clamp) 'x)))
                (list 'forall '[x Int] (list '= 10 (list (f 'clamp) 'x)))]]
    (let [r (check 'wrong prop)]
      (is (= :not-checked (:kernel r)) (pr-str prop))
      (is (not (re-find #"recursive call is not closed" (str (:detail r)))) (pr-str r)))))

(deftest arities-that-call-each-other-stay-a-recursion
  (let [[_ e] (check-seen 'cycle (list 'forall '[n Nat] (list '= 0 (list (f 'countdown) 'n))))
        rs (records e)]
    (is (= [true true] [(:recursive? (rs '[countdown 0])) (:recursive? (rs '[countdown 1]))]) (pr-str rs)))
  (is (= :not-checked (:kernel (check 'cycle-wrong (list 'forall '[n Nat] (list '= 1 (list (f 'countdown) 'n))))))))
