(ns writ.kernel.expr-test
  "Ported from Ansatz's test/ansatz/kernel/name_test.clj and
  test/ansatz/kernel/expr_hash_test.clj (Apache 2.0): hierarchical names,
  the auxiliary-name operations that keep macro scopes, and Expr hashing
  and structural equality.  Hashes ignore binder names, binder info and
  metadata payloads, as Lean's; equality decides the rest."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.reduce :as r]))

(defn- nm [s] (n/from-string s))
(def ^:private prop e/prop)

(deftest names
  (is (= (nm "Nat.add") (nm "Nat.add")))
  (is (= "Nat.add.comm" (str (nm "Nat.add.comm"))))
  (is (not= (nm "Nat.add") (nm "Nat.sub")))
  (is (neg? (n/compare-names (nm "Nat") (nm "Nat.add"))) "a prefix sorts first")
  (testing "aux names keep macro scopes at the end"
    (is (= (nm "x_1._@.M._hyg.3") (n/append-after (nm "x._@.M._hyg.3") 1)))
    (is (= (nm "x_ih._@.M._hyg.3") (n/append-after (nm "x._@.M._hyg.3") "_ih")))
    (is (= (nm "x_1") (n/append-after (nm "x") 1)))))

(deftest names-print-and-read-back
  (testing "a part a plain dotted name can't carry is written «part», as Lean writes it"
    (doseq [[parts printed] [[["Foo" "a.b"] "Foo.«a.b»"]
                             [["Foo" ""] "Foo.«»"]
                             [["Foo" "12"] "Foo.«12»"]
                             [["«x" "y"] "««x».y"]]]
      (let [n (reduce n/mk-str n/anonymous parts)]
        (is (= printed (str n)))
        (is (= n (nm (str n))) printed))))
  (testing "numbers and ordinary parts are unchanged"
    (let [n (n/mk-num (n/mk-str n/anonymous "_private") 0)]
      (is (= "_private.0" (str n)))
      (is (= n (nm (str n)))))
    (is (= "x._@.M._hyg.3" (str (nm "x._@.M._hyg.3"))))))

(deftest hashes-ignore-what-equality-ignores
  (let [h e/hash-of]
    (is (= (h (e/pi "x" prop prop :default)) (h (e/pi "y" prop prop :implicit))))
    (is (= (h (e/lam "x" prop (e/bvar 0) :default)) (h (e/lam "y" prop (e/bvar 0) :inst-implicit))))
    (is (= (h (e/mdata [["a" "1"]] prop)) (h (e/mdata [["b" "2"]] prop))))
    (is (not= (h prop) (h (e/sort (l/succ l/zero)))))
    (is (not= (h (e/bvar 0)) (h (e/bvar 1))))))

(deftest structural-equality
  (testing "binder names and info ignored, metadata payloads not"
    (is (r/expr-eq? (e/pi "x" prop prop :default) (e/pi "y" prop prop :implicit)))
    (is (not= (e/pi "x" prop prop :default) (e/pi "y" prop prop :implicit)) "Clojure = is strict")
    (is (not (r/expr-eq? (e/mdata [["a" "1"]] prop) (e/mdata [["a" "2"]] prop)))))
  (testing "string literals with colliding hashes"
    (is (= (e/hash-of (e/str-lit "Aa")) (e/hash-of (e/str-lit "BB"))))
    (is (not (r/expr-eq? (e/str-lit "Aa") (e/str-lit "BB")))))
  (testing "a deep shared DAG compares in time linear in its nodes"
    (let [tower (fn [x k] (reduce (fn [t i] (e/app t t)) x (range k)))
          a (tower (e/lam "x" prop (e/bvar 0) :default) 40)
          a' (tower (e/lam "y" prop (e/bvar 0) :implicit) 40)
          other (tower (e/lam "x" prop prop :default) 40)]
      (is (r/expr-eq? a a'))
      (is (not (r/expr-eq? a other))))))

;; --- substitution and application spines, small and past the caches' start ----------------

(defn- naive-instantiate-rev
  "instantiate-rev by its definition, walking every path: no cache, no skipping."
  [x subst o]
  (let [n (count subst)]
    (case (int (e/tag x))
      0 (let [i (e/bvar-idx x)]
          (cond (< i o) x
                (< (- i o) n) (e/lift (nth subst (- n 1 (- i o))) o)
                :else (e/bvar (- i n))))
      3 (e/app (naive-instantiate-rev (e/app-fn x) subst o) (naive-instantiate-rev (e/app-arg x) subst o))
      (4 5) ((if (e/lam? x) e/lam e/pi) (e/binder-name x) (naive-instantiate-rev (e/binder-type x) subst o)
             (naive-instantiate-rev (e/binder-body x) subst (inc o)) (e/binder-info x))
      x)))

(defn- shared-tower
  "A term of 2^k paths and about 2k distinct nodes, loose bound variables at
  every depth, under binders so the same node is met at several offsets."
  [k]
  (reduce (fn [t i] (e/lam (str "x" i) t (e/app (e/app t (e/bvar (mod i 4))) t) :default))
          (e/app (e/bvar 0) (e/bvar 5)) (range k)))

(deftest instantiate-rev-small-and-large
  (let [subst [(e/fvar 1) (e/app (e/fvar 2) (e/bvar 0)) (e/fvar 3)]]
    (doseq [k [1 3 6 9]]
      (let [x (shared-tower k)]
        (testing (str "a tower of " k)
          (is (= (naive-instantiate-rev x subst 0) (e/instantiate-rev x subst)))
          (is (= (naive-instantiate-rev x [(e/fvar 9)] 0) (e/instantiate1 x (e/fvar 9)))))))
    (testing "the cache is per binder depth: one node met at two offsets"
      (let [t (reduce (fn [t _] (e/app t (e/bvar 1))) (e/bvar 0) (range 40))
            x (e/app t (e/lam "y" prop t :default))]
        (is (= (naive-instantiate-rev x subst 0) (e/instantiate-rev x subst)))))))

(deftest equality-past-the-pair-memo
  (let [chain (fn [leaf nm] (reduce (fn [t i] (e/app (e/lam nm prop t :default) t)) leaf (range 80)))]
    (is (e/equal? (chain (e/bvar 0) "x") (chain (e/bvar 0) "x") true))
    (is (not (e/equal? (chain (e/bvar 0) "x") (chain (e/bvar 1) "x") true)) "a leaf differs at the bottom")
    (is (not (e/equal? (chain (e/bvar 0) "x") (chain (e/bvar 0) "y") true)) "a binder name differs")
    (is (e/equal? (chain (e/bvar 0) "x") (chain (e/bvar 0) "y") false) "binder names ignored")))

(deftest application-spines
  (let [f (e/const (nm "f") [])
        args (mapv e/bvar (range 10))
        x (e/mk-apps f args)]
    (is (= args (e/get-app-args x)))
    (is (vector? (e/get-app-args x)))
    (is (= [] (e/get-app-args f)))
    (is (identical? f (e/get-app-fn x)))
    (is (= 10 (e/get-app-num-args x)))
    (is (= [(e/bvar 3)] (e/get-app-args (e/app (e/lam "x" prop (e/bvar 0) :default) (e/bvar 3)))))))
