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
