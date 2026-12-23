(ns writ.kernel.share-test
  "One copy of equal terms in a checker's caches (writ-c7d.147): writ.kernel.expr/share
  gives a table's node equal to a term in every field, and a checker stores and returns
  those nodes, with the answers of a checker that keeps no table."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.expr :as e]
            [writ.kernel.init-env :as init]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]))

(defn- nm [s] (n/from-string s))
(defn- c ([s] (e/const (nm s) [])) ([s lvls] (e/const (nm s) lvls)))
(defn- lam [x d body] (e/lam x d body :default))
(defn- ap [f & xs] (e/mk-apps f xs))
(def ^:private nat (c "Nat"))

(defn- tower
  "A term of 2n nodes over x, built afresh on each call."
  [x n]
  (reduce (fn [t _] (ap (c "Nat.succ") t)) x (range n)))

(deftest equal-terms-share-one-node
  (let [t (e/table-new)
        x (tower (e/bvar 0) 30)
        y (tower (e/bvar 0) 30)]
    (is (not (identical? x y)))
    (is (identical? (e/share t x) (e/share t y)) "equal terms built apart get one node")
    (is (e/equal? x (e/share t x) true) "the node is equal to the term in every field")
    (is (identical? (e/app-arg (e/share t (ap (c "f") x))) (e/share t y)) "a subterm shares too")
    (is (identical? (e/share t x) (e/share t (e/share t x))) "a table node is its own")))

(deftest terms-differing-anywhere-stay-apart
  (let [t (e/table-new)
        pairs [[(lam "x" nat (e/bvar 0)) (lam "y" nat (e/bvar 0)) "binder names"]
               [(lam "x" nat (e/bvar 0)) (e/lam "x" nat (e/bvar 0) :implicit) "binder info"]
               [(e/let-expr "x" nat (c "a") (e/bvar 0) false) (e/let-expr "x" nat (c "a") (e/bvar 0) true)
                "a let's non-dependence"]
               [(e/proj (nm "Prod") 0 (c "p")) (e/proj (nm "Prod") 1 (c "p")) "a projection's index"]
               [(e/proj (nm "Prod") 0 (c "p")) (e/proj (nm "PProd") 0 (c "p")) "a projection's structure"]
               [(e/mdata {:a 1} (c "a")) (e/mdata {:a 2} (c "a")) "metadata"]
               [(c "List" [l/zero]) (c "List" [(l/succ l/zero)]) "universe levels"]
               [(e/nat-lit 1) (e/nat-lit 2) "literals"]
               [(e/fvar 1) (e/fvar 2) "free variables"]
               [(ap (c "f") (c "a")) (ap (c "f") (c "b")) "an argument"]]]
    (doseq [[x y what] pairs]
      (let [sx (e/share t x), sy (e/share t y)]
        (is (not (identical? sx sy)) what)
        (is (e/equal? x sx true) what)
        (is (e/equal? y sy true) what)))))

(deftest a-node-of-another-table-is-not-taken
  (let [t1 (e/table-new), t2 (e/table-new)
        x (tower (c "Nat.zero") 10)
        s1 (e/share t1 x)
        y (tower (c "Nat.zero") 10)
        s2 (e/share t2 y)]
    (is (identical? s2 (e/share t2 x)) "x, shared in t1 first, gets t2's node in t2")
    (is (identical? s1 (e/share t1 y)) "and y, shared in t2 first, t1's in t1")
    (is (not (identical? s1 s2)))))

(defn- unshared [E] (dissoc (tc/mk-tc E) :shared))

(deftest a-sharing-checker-returns-one-copy-and-the-same-answers
  (let [_ @init/env
        E @init/env
        id (lam "x" nat (e/bvar 0))
        id2 (lam "y" nat (e/bvar 0))
        a (tower (c "Nat.zero") 20)
        b (tower (c "Nat.zero") 20)]
    (testing "equal results built apart come back as one node"
      (let [t (tc/mk-tc E)]
        (is (identical? (tc/whnf t (ap id a)) (tc/whnf t (ap id2 b))))))
    (testing "a checker without a table returns each as it built it"
      (let [t (unshared E)]
        (is (not (identical? (tc/whnf t (ap id a)) (tc/whnf t (ap id2 b)))))))
    (testing "the answers are the same either way, true and false"
      (doseq [[what mk] [["shared" tc/mk-tc] ["unshared" unshared]]]
        (let [t (mk E)
              two (ap (c "Nat.add") (e/nat-lit 1) (e/nat-lit 1))]
          (is (tc/def-eq? t two (e/nat-lit 2)) what)
          (is (not (tc/def-eq? t two (e/nat-lit 3))) what)
          (is (tc/def-eq? t (ap id a) b) what)
          (is (not (tc/def-eq? t (ap id a) (tower (c "Nat.zero") 21))) what)
          (is (tc/def-eq? t (tc/infer-type t (ap id a)) nat) what)
          (is (thrown? clojure.lang.ExceptionInfo (tc/check t (ap id (c "Bool.true"))))
              (str what ": an ill-typed application is refused")))))))
