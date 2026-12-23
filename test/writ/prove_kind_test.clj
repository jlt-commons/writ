(ns writ.prove-kind-test
  "The prover keeps a collection literal's kind: a vector literal is a
  vector, a list is not, and = still compares them element by element
  (writ-c7d.40)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.prove :as prover]
            [writ.prove.term :as t]
            [writ.prove.rewrite :as rw]
            [writ.prove.translate :as tr]))

(defn- norm
  ([x] (norm {} x))
  ([opts x] (rw/normalize (rw/context opts) x)))

(defn- lowered [locals form]
  (tr/lower-term (tr/context {}) locals form))

(defn- n [locals form] (norm {:types '{x Int xs (List Int)}} (lowered locals form)))

(deftest a-vector-literal-is-a-vector
  (is (= [:lit true] (n '[x] '(vector? [:ready 0]))))
  (is (= [:lit true] (n '[x] '(vector? [:ready x]))))
  (is (= [:lit true] (n '[x] '(vector? []))))
  (is (= [:lit true] (norm [:call 'vector? (t/value->term [:ready 0])])))
  (testing "and the other ops still read it as its elements"
    (is (= [:lit 2] (n '[x] '(count [:ready x]))))
    (is (= [:lit :ready] (n '[x] '(nth [:ready x] 0))))
    (is (= 'x (n '[x] '(nth [:ready x] 1))))
    (is (= 'x (n '[x] '(let [[_ v] [:ready x]] v))))
    (is (= [:lit true] (n '[x] '(= [:ready x] [:ready x]))))
    (is (= [:lit true] (n '[x] '(and (vector? [:ready x]) (= 2 (count [:ready x])) (= :ready (first [:ready x]))))))))

(deftest a-list-is-not-a-vector
  (is (= [:lit false] (n '[x] '(vector? (list :ready x)))))
  (is (= [:lit false] (n '[x] '(vector? '(:ready 0)))))
  (is (= [:lit false] (n '[x] '(vector? '()))))
  (is (= [:lit false] (norm [:call 'vector? (t/value->term '(:ready 0))])))
  (testing "but it is = to the vector of the same elements, as in Clojure"
    (is (= [:lit true] (n '[x] '(= [:ready x] (list :ready x)))))
    (is (= [:lit true] (n '[x] '(= [1] '(1)))))
    (is (= [:lit true] (norm [:call '= (t/value->term [[1]]) (t/value->term '((1)))])))))

(deftest vector-makers-make-vectors
  (is (= [:lit true] (n '[x] '(vector? (vector x 1)))))
  (is (= [:lit true] (n '[xs] '(vector? (vec xs)))))
  (is (= [:lit true] (n '[xs] '(vector? (conj (vec xs) 1)))))
  (is (= [:lit true] (n '[x] '(vector? (conj [x] 1)))))
  (is (= [:lit true] (n '[xs] '(vector? (into [] xs))))))

(deftest a-seq-of-a-vector-is-not-known-to-be-one
  ;; rest and seq of a vector are seqs: never proved vectors
  (is (not= [:lit true] (n '[x] '(vector? (rest [x 1])))))
  (is (not= [:lit true] (n '[x] '(vector? (seq [x 1])))))
  (is (not= [:lit true] (n '[x] '(vector? (map inc [x 1])))))
  (is (not= [:lit true] (n '[x] '(vector? (cons 1 [x]))))))

(deftest nested-literals-keep-their-kinds
  (is (= [:lit true] (n '[x] '(vector? (first [[x]])))))
  (is (= [:lit false] (n '[x] '(vector? (first ['(1)])))))
  (is (= [:lit true] (n '[x] '(vector? (get {:a [x]} :a)))))
  (is (= [:lit true] (n '[x] '(vector? (second (list 1 [x]))))))
  (is (= [:lit true] (norm [:call 'vector? [:call 'first (t/value->term [[1] '(2)])]])))
  (is (= [:lit false] (norm [:call 'vector? [:call 'second (t/value->term [[1] '(2)])]]))))

(deftest other-values-are-not-vectors
  (is (= [:lit false] (n '[x] '(vector? nil))))
  (is (= [:lit false] (n '[x] '(vector? 1))))
  (is (= [:lit false] (n '[x] '(vector? x))))
  (is (= [:lit false] (n '[x] '(vector? {:a x}))))
  (is (= [:lit false] (n '[x] '(vector? #{1}))))
  (is (= [:lit false] (n '[x] '(vector? :k)))))

(deftest a-map-literal-is-a-map-and-a-vector-is-not
  (is (= [:lit true] (n '[x] '(map? {:a x}))))
  (is (= [:lit true] (n '[x] '(map? (assoc {} :a x)))))
  (is (= [:lit false] (n '[x] '(map? [:a x]))))
  (is (= [:lit false] (n '[x] '(map? (list :a x)))))
  (is (= [:lit false] (n '[x] '(map? #{1}))))
  (is (= [:lit false] (n '[x] '(map? nil)))))

(deftest a-kind-that-is-not-known-is-not-decided
  ;; a list typed (List Int) may be a vector or a list
  (is (= 'vector? (second (n '[xs] '(vector? xs)))))
  (is (= 'vector? (second (n '[xs] '(vector? (rest xs)))))))

(deftest a-vector-prints-as-one
  (testing "str of a closed vector is computed as the vector prints"
    (is (= [:lit "[1 2]"] (norm [:call 'str (t/value->term [1 2])])))
    (is (= [:lit "[1]"] (norm [:call 'str [:call 'vector [:lit 1]]]))))
  (testing "and of a list, as it prints"
    (is (= [:lit "(1 2)"] (norm [:call 'str (t/value->term '(1 2))])))))

(deftest a-term-means-its-kind
  (is (vector? (t/evaluate (t/value->term [1 2]))))
  (is (not (vector? (t/evaluate (t/value->term '(1 2))))))
  (is (= [1 2] (t/evaluate (t/value->term [1 2]))))
  (is (= '[:ready 0] (t/show (t/value->term [:ready 0]))))
  (is (= '(list :ready 0) (t/show (t/value->term '(:ready 0))))))

(deftest the-rules-and-the-normaliser-still-agree-with-the-runtime
  (is (:ok (rw/self-test)))
  (is (:ok (rw/ground-check 600 7))))

;; --- laws ------------------------------------------------------------------------

(def ^:private target 'writ.prove-kind-test.code)

(def ^:private forms
  '[(ns writ.prove-kind-test.code)
    (defn ready [x] [:ready 0])
    (defn ready-with [x] [:ready x])
    (defn listed [x] (list :ready x))])

(defn- law [prop]
  (let [[defs own] (prover/definitions [[target forms]])]
    {:prop prop :defs defs :own own :target target :tenv {}}))

(deftest a-constant-step-law-is-proved
  (is (:proved (prover/prove-law (law '(forall [x Int] (vector? (writ.prove-kind-test.code/ready x)))))))
  (is (:proved (prover/prove-law (law '(forall [x Int]
                                         (let [r (writ.prove-kind-test.code/ready-with x)]
                                           (and (vector? r) (= 2 (count r)) (= :ready (first r))
                                                (= x (second r)))))))))
  (is (:proved (prover/prove-law (law '(forall [x Int] (= (writ.prove-kind-test.code/listed x)
                                                          (writ.prove-kind-test.code/ready-with x))))))
      "a list is = to the vector of its elements"))

(deftest a-false-kind-law-is-not-proved
  (is (not (:proved (prover/prove-law (law '(forall [x Int] (vector? (writ.prove-kind-test.code/listed x))))))))
  (is (not (:proved (prover/prove-law (law '(forall [x Int] (not (vector? (writ.prove-kind-test.code/ready x))))))))))

(defn- proved? [prop]
  (boolean (:proved (prover/prove-law {:prop prop :defs {} :tenv {} :target 'none :own {}
                                       :allow-vacuous true}))))

(deftest mapv-and-filterv-make-vectors
  ;; writ-c7d.44: mapv and filterv were read as map and filter, seqs, so the prover proved
  ;; (not (vector? (mapv inc xs))) and (= "()" (str (mapv inc []))), false on Jolt
  (testing "on Jolt"
    (is (vector? (mapv inc [1])))
    (is (vector? (filterv even? [1 2])))
    (is (vector? (mapv inc '(1))))
    (is (vector? (subvec [1 2] 1)))
    (is (= "[]" (str (mapv inc []))))
    (is (= "[2]" (str (mapv inc [1]))))
    (is (= [2 3 0] (conj (mapv inc [1 2]) 0)))
    (is (false? (= (mapv identity [##NaN]) (map identity [##NaN])))))
  (testing "the rewriter"
    (is (= [:lit true] (n '[xs] '(vector? (mapv inc xs)))))
    (is (= [:lit true] (n '[xs] '(vector? (filterv even? xs)))))
    (is (= [:lit true] (n '[xs] '(vector? (mapv + xs xs)))))
    (is (= [:lit true] (n '[xs] '(= (mapv inc xs) (map inc xs)))) "= still reads the elements alone")
    (is (= [:lit "[]"] (n '[x] '(str (mapv inc [])))))
    (is (= [:lit true] (n '[xs] '(= (filterv even? xs) (filter even? xs)))))
    (is (not= [:lit true] (norm {:types '{xs (List Double!)}} [:call '= [:call 'mapv [:cfn 'identity] 'xs]
                                                                  [:call 'map [:cfn 'identity] 'xs]]))
        "elements that may be a NaN"))
  (testing "proved"
    (doseq [law '[(forall [xs (Vec Int)] (vector? (mapv inc xs)))
                  (forall [xs (List Int)] (vector? (filterv even? xs)))
                  (forall [xs (Vec Int)] (vector? (subvec xs 0)))
                  (forall [xs (Vec Int)] (= (str (mapv inc [])) "[]"))
                  (forall [xs (Vec Int)] (= (filterv even? xs) (filter even? xs)))
                  (forall [xs (Vec Int)] (= (count (mapv inc xs)) (count xs)))]]
      (is (proved? law) (pr-str law))))
  (testing "and a false law of the same shape is not"
    (is (false? (seq? (mapv inc [1]))))
    (is (= "(2)" (str (map inc [1]))))
    (doseq [law '[(forall [xs (Vec Int)] (not (vector? (mapv inc xs))))
                  (forall [xs (List Int)] (not (vector? (filterv even? xs))))
                  (forall [xs (Vec Int)] (seq? (mapv inc xs)))
                  (forall [xs (Vec Int)] (= (str (mapv inc [])) "()"))
                  (forall [xs (Vec Int)] (= (str (filterv even? [])) "()"))
                  (forall [xs (Vec Int)] (= (str (mapv inc [1])) "(2)"))
                  (forall [xs (Vec Int)] (= (first (conj (mapv inc [1 2]) 0)) 0))
                  (forall [xs (Vec Int)] (vector? (map inc xs)))]]
      (is (not (proved? law)) (pr-str law)))))

(def ^:private kind-forms
  '[(defn index-of [ids id]
      (when (seq ids) (if (= id (first ids)) 0 (when-let [i (index-of (rest ids) id)] (inc i)))))
    (defn kind-of [xs] (if (seq xs) (vector? xs) false))
    (defn tail [xs] (if (seq xs) (rest xs) xs))])

(defn- proved-with? [prop]
  (let [[defs own] (prover/definitions [['p3.kind kind-forms]])]
    (boolean (:proved (prover/prove-law {:prop prop :defs defs :tenv {} :target 'p3.kind :own own
                                         :allow-vacuous true})))))

(deftest a-vector-of-a-seq-is-read-as-the-seq-where-only-its-elements-count
  ;; after writ-c7d.44 kept mapv a vector, an induction hypothesis about (filterv p t)
  ;; or (index-of (mapv first cs) id) no longer met the seq the goal held
  (testing "on Jolt"
    (is (= (filterv odd? [1 3]) (filter odd? [1 3]) [1 3]))
    (is (not= (filterv odd? []) nil))
    (is (= "()" (str (rest (mapv inc [1])))) "rest of a vector is a seq")
    (is (not (vector? (rest (mapv inc [1 2]))))))
  (testing "= of (filterv p t) is = of (filter p t)"
    (is (proved? '(forall [t (Vec Int)] (=> (every? odd? t) (= (filterv odd? t) t)))))
    (is (not (proved? '(forall [t (Vec Int)] (= (filterv odd? t) t)))))
    (is (not (proved? '(forall [t (Vec Int)] (=> (every? odd? t) (= (filterv odd? t) (seq t)))))))
    (is (not (proved? '(forall [t (Vec Double!)] (= (mapv identity t) (map identity t)))))))
  (testing "a fn that reads its argument only by its elements"
    (is (proved-with? '(forall [cs (Vec Int)] (forall [id Int] (= (boolean (p3.kind/index-of (mapv inc cs) id)) (boolean (p3.kind/index-of (map inc cs) id)))))))
    (is (not (proved-with? '(forall [cs (Vec Int)] (= (p3.kind/kind-of (mapv inc cs)) (p3.kind/kind-of (map inc cs)))))))
    (is (not (proved-with? '(forall [cs (Vec Int)] (= (str (p3.kind/tail (mapv inc cs))) (str (p3.kind/tail (map inc cs))))))))))
