(ns writ.symbolic-finite-test
  "What the prover reads of finite values: a choice of literals, a tuple as the vector writ
  draws, a vector applied to an index or assoc'd at one, nth of a map, a def read through
  an alias, and a law over every item of a literal collection taken one item at a time."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.java.io :as io]
            [writ.book]
            [writ.prove :as prover]
            [writ.prove.scheme :as sc]
            [writ.prove.symbolic :as sym]
            [writ.prove.translate :as tr]))

(defn- proves? [opts hyps g] (boolean (try (sym/prove opts hyps g) (catch Throwable _ false))))

(deftest a-choice-of-literals-is-one-of-them
  (let [opts {:types '{c (Or :white :black) n (Or 0 1 2)} :defs {} :tenv {}}
        white? [:call '= 'c [:lit :white]]]
    (is (proves? opts [] [:if white? [:lit true] [:call '= 'c [:lit :black]]]))
    (is (proves? opts [] [:call '<= 'n [:lit 2]]))
    (is (proves? opts [] [:call '<= [:lit 0] 'n]))
    (testing "and not any one of them"
      (is (not (proves? opts [] white?)))
      (is (not (proves? opts [] [:call '< 'n [:lit 2]])))
      (is (not (proves? opts [] [:call 'keyword? 'n]))))
    (testing "the formula agrees with running it at each value"
      (doseq [c [:white :black] n [0 1 2]]
        (is (true? (sym/agrees? opts [:if white? 'n [:lit 7]] {'c c 'n n})))))
    (testing "a choice of values of other kinds: one of its parts"
      (let [o {:types '{x (Or :none Int)} :defs {} :tenv {}}]
        (is (proves? o [] [:if [:call 'keyword? 'x] [:call '= 'x [:lit :none]] [:call 'integer? 'x]]))
        (is (not (proves? o [] [:call 'integer? 'x])))))))

(deftest a-tuple-is-a-vector
  (let [opts {:types '{xs (Tuple Int Bool)} :defs {} :tenv {}}]
    (is (proves? opts [] [:call 'vector? 'xs]))
    (is (proves? opts [] [:call 'not [:call 'seq? 'xs]]))
    (is (not (proves? opts [] [:call 'seq? 'xs])))
    (testing "seq? of a list is true"
      (is (proves? {} [] [:call 'seq? [:call 'list [:lit 1]]]))
      (is (proves? {} [] [:call 'not [:call 'seq? [:lit 1]]])))))

(deftest a-vector-applied-to-an-index-is-its-nth
  (let [opts {:types '{xs (Tuple Bool Bool) i (Or 0 1)} :defs {} :tenv {}}]
    (is (proves? opts [] [:call '= [:ap 'xs 'i] [:call 'nth 'xs 'i]]))
    (is (not (proves? opts [] [:call '= [:ap 'xs [:lit 0]] [:call 'nth 'xs [:lit 1]]])))
    (testing "past its end it throws, as Clojure's does"
      (doseq [i [0 1 2 -1]]
        (is (true? (sym/throws-agree? {:types '{xs (Tuple Bool Bool) j Int} :defs {} :tenv {}}
                                      [:ap 'xs 'j] {'xs [true false] 'j i}))
            (str i))))))

(deftest assoc-at-an-index-of-a-vector
  (let [opts {:types '{xs (Tuple Int Int) x Int i (Or 0 1 2)} :defs {} :tenv {}}]
    (is (proves? opts [] [:call '= [:call 'assoc 'xs [:lit 0] 'x] [:call 'vector 'x [:call 'nth 'xs [:lit 1]]]]))
    (is (proves? opts [] [:call '= [:lit 3] [:call 'count [:call 'assoc 'xs [:lit 2] 'x]]]))
    (is (proves? opts [] [:call '= 'x [:call 'nth [:call 'assoc 'xs 'i 'x] 'i]]))
    (is (not (proves? opts [] [:call '= [:call 'assoc 'xs [:lit 1] 'x] 'xs])))
    (testing "the formula agrees with running it, a throw past the end included"
      (doseq [i [-1 0 1 2 3]]
        (let [o {:types '{xs (Tuple Int Int) j Int} :defs {} :tenv {}}
              env {'xs [4 5] 'j i}]
          (is (true? (sym/agrees? o [:call '= [:call 'count [:call 'assoc 'xs 'j [:lit 9]]] [:lit 2]] env)) (str i))
          (is (true? (sym/throws-agree? o [:call 'assoc 'xs 'j [:lit 9]] env)) (str i)))))))

(deftest nth-of-a-map-throws
  (is (true? (sym/throws-agree? {} [:call 'nth [:call 'hash-map [:lit 0] [:lit 1]] [:lit 0]] {}))))

(deftest a-def-is-read-through-the-alias-the-code-names-it-by
  (require 'writ.spec-demo.ewd840-proof-spec)
  (let [forms (writ.book/read-forms (io/resource "writ/spec_demo/ewd840_proof_spec.clj"))
        [defs] (prover/definitions [['writ.spec-demo.ewd840-proof-spec forms]])
        rank (get defs 'writ.spec-demo.ewd840-proof-spec/rank)]
    (is (some? rank))
    (is (nil? (:outside rank)) (str (:outside rank)))))

(defn- goals [p] (:goals (sc/goal (tr/context {}) '[x] p)))

(deftest every-item-of-a-literal-collection-is-a-goal
  (is (= 3 (count (goals '(every? (fn [i] (if (pos? i) (< i x) true)) '[0 1 2])))))
  (is (= 4 (count (goals '(every? (fn [i] (every? (fn [j] (< i (+ j x))) '[0 1])) [0 1])))))
  (is (= 2 (count (goals '(every? (fn [i] (and (< i x) (> i x))) '#{3})))))
  (is (= 1 (count (goals '(every? (fn [i] (< i x)) []))))
      "none: true")
  (testing "a collection that is no literal stays one goal"
    (is (= 1 (count (goals '(every? (fn [i] (< i 9)) (range x))))))
    (is (= 1 (count (goals '(every? (fn [i] (< i 9)) [x 1]))))))
  (testing "each goal is the body at its item, so a false one is not proved"
    (let [opts {:types '{x Int} :defs {} :tenv {}}
          [g0 g1] (goals '(every? (fn [i] (if (< x 0) (< i x) true)) '[0 -9]))]
      (is (not (proves? opts [] g0)))
      (is (not (proves? opts [] g1))))
    (let [opts {:types '{x Int} :defs {} :tenv {}}]
      (is (every? #(proves? opts [] %) (goals '(every? (fn [i] (if (> x 5) (< i x) true)) '[0 5])))))))

(deftest an-assoc-of-a-known-key-adds-no-definitions
  ;; an entry whose key is known to be, or not to be, the key assoc'd keeps its guard
  ;; as it is: a chain of them on a record stays as small as the record
  (let [opts {:types '{m {:a Int :b Int :c Int}} :defs {} :tenv {}}
        g [:call '= [:call 'get [:call 'assoc [:call 'assoc [:call 'assoc 'm [:lit :a] [:lit 1]] [:lit :b] [:lit 2]] [:lit :c] [:lit 3]]
                     [:lit :a]]
           [:lit 1]]
        f (sym/formula opts [] g)]
    (is (proves? opts [] g))
    (is (< (count (:decls f)) 12) (str (count (:decls f)) " declarations"))))
