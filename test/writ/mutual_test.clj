(ns writ.mutual-test
  "Mutual recursion: fns declared ahead may call each other, and a group
  terminates when one parameter of each never grows and shrinks around
  every cycle."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.check :as ck]
            [writ.core :as core]
            [writ.spec :as spec]))

(defn- law-result [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- book-error [forms]
  (try (binding [ck/*affine* false ck/*descend-all* true] (core/check-book forms)) nil
       (catch clojure.lang.ExceptionInfo e (ex-message e))))

(deftest fns-declared-ahead-may-call-each-other
  (is (nil? (book-error '[(declare odd-n?)
                          (defn even-n? [^Int n] (if (pos? n) (odd-n? (dec n)) true))
                          (defn odd-n? [^Int n] (if (pos? n) (even-n? (dec n)) false))])))
  (testing "untyped numeric descent is refused because large doubles loop on dec"
    (is (re-find #"call each other"
                 (str (book-error '[(declare odd-n?)
                                    (defn even-n? [n] (if (pos? n) (odd-n? (dec n)) true))
                                    (defn odd-n? [n] (if (pos? n) (even-n? (dec n)) false))]))))))

(deftest a-call-may-pass-the-parameter-on-when-the-cycle-shrinks-it
  (is (nil? (book-error '[(declare g)
                          (defn f [^Int n] (g n))
                          (defn g [^Int n] (if (pos? n) (f (dec n)) 0))]))))

(deftest mutual-climbing-and-decreasing-cycle-is-refused
  (is (re-find #"call each other"
               (str (book-error '[(declare g)
                                  (defn f [^Nat i ^Nat b] (if (< i b) (g (inc i) b) 0))
                                  (defn g [^Nat i ^Nat b] (if (zero? i) 0 (f (dec i) b)))])))))

(deftest mutual-defn-level-recur-participates-in-group-checks
  (testing "climbing defn-level recur cycling with mutual callee is refused"
    (is (re-find #"call each other"
                 (str (book-error '[(declare g)
                                    (defn f [^Nat i] (if (< i 1) (recur (inc i)) (g i)))
                                    (defn g [^Nat i] (if (pos? i) (f (dec i)) 0))])))))
  (testing "Nat-breaking defn-level recur in mutual group is refused"
    (is (re-find #"preserve Nat|call each other"
                 (str (book-error '[(declare g)
                                    (defn f [^Nat a ^Nat b] (if (pos? a) (recur (dec a) -1) (g a b)))
                                    (defn g [^Nat x ^Nat y]
                                      (if (zero? y) 0 (if (pos? x) (f (dec x) y) (g x (dec y)))))])))))
  (testing "lexicographic defn-level recur preserving group parameter stays accepted"
    (is (nil? (book-error '[(declare g)
                            (defn f [^Int x ^Int y]
                              (if (pos? y) (recur x (dec y)) (if (pos? x) (g (dec x)) 0)))
                            (defn g [^Int x] (if (pos? x) (f x 5) 0))])))))

(deftest a-cycle-that-never-shrinks-is-refused
  (is (re-find #"`f` and `g` call each other"
               (str (book-error '[(declare g) (defn f [n] (g n)) (defn g [n] (f n))])))))

(deftest a-parameter-that-grows-on-one-call-is-refused
  (is (re-find #"call each other"
               (str (book-error '[(declare g)
                                  (defn f [n] (g (inc n)))
                                  (defn g [n] (if (pos? n) (f (dec n)) 0))])))))

(deftest a-forward-call-needs-a-declare
  (is (re-find #"defined later"
               (str (book-error '[(defn f [n] (g n)) (defn g [n] (if (pos? n) (f (dec n)) 0))])))))

(deftest a-declared-name-must-be-defined
  (is (re-find #"declared but never defined"
               (str (book-error '[(declare g) (defn f [n] (if (pos? n) (g (dec n)) 0))])))))

(deftest mutual-recursion-in-a-spec
  (let [r (spec/check 'writ.spec-demo.ping-spec {:seed 42})]
    (is (:ok r) (:message r))
    (testing "a law the prover reaches by unfolding through the calls between them"
      (is (= :proved (:status (law-result r 'two-more-keeps-the-parity))) (pr-str (law-result r 'two-more-keeps-the-parity)))
      (is (= :proved (:status (law-result r 'a-tree-is-one-more-than-its-forest)))))))

(defn- nodes [t] (inc (reduce + 0 (map nodes (second t)))))

(deftest a-tree-of-lists-stays-near-the-size
  ;; a node's (List Tree) of children is a collection inside the tree: at
  ;; most the root of the size long, or each level multiplies the last
  (require 'writ.spec-demo.ping-spec)
  (let [tenv (spec/type-env 'writ.spec-demo.ping-spec)
        g ((requiring-resolve 'writ.spec.gen/type->gen) 'Tree tenv)
        gen (requiring-resolve 'clojure.test.check.generators/generate)
        sizes (for [i (range 100)] (nodes (gen g 50 i)))]
    (is (< (apply max sizes) 300))))

(deftest a-value-checked-once-is-remembered-not-misjudged
  (require 'writ.spec-demo.ping-spec)
  (let [tenv (spec/type-env 'writ.spec-demo.ping-spec)
        conforms? (requiring-resolve 'writ.spec.prop/conforms?)
        t [:node [[:node []] [:node []]]]
        bad [:node [[:leaf]]]]
    (is (true? (conforms? 'Tree t tenv)))
    (is (true? (conforms? 'Tree t tenv)))
    (is (true? (conforms? 'Tree (second (second t)) tenv)))
    (is (false? (conforms? 'Tree bad tenv)))
    (is (false? (conforms? 'Tree bad tenv)))))
