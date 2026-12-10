(ns writ.lower-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lower :as l]))

(deftest binding-names-covers-destructuring
  (is (= '[a m] (l/binding-names '{:keys [a] :as m :or {a 1}})))
  (is (= '[x y z] (l/binding-names '{x :x [y] :ys {:keys [z]} :nested})))
  (is (= '[a xs all] (l/binding-names '[a & xs :as all])))
  (is (= '[a b c] (l/binding-names '{:foo/keys [a] :strs [b] :syms [c]})))
  (is (= '[x y z] (l/binding-names '{:keys [foo/x] :syms [bar/y] :strs [z]}))))

(deftest transform-free-respects-sequential-bindings
  (let [f (fn [s] (if (= 'x s) 'z s))]
    (is (= '(let [x z y x] [x y])
           (l/transform-free '(let [x x y x] [x y]) #{} f)))
    (is (= '(loop [x z y x] [x y])
           (l/transform-free '(loop [x x y x] [x y]) #{} f)))))

(deftest transform-free-respects-function-quote-and-quantifier-scope
  (let [f (fn [s] (if (contains? '#{f x g} s) 'z s))]
    (is (= '(fn f [x] (z f x))
           (l/transform-free '(fn f [x] (g f x)) #{} f)))
    (is (= '(fn f [x] (g f x))
           (l/transform-free '(fn f [x] (g f x)) #{'g} f)))
    (is (= '(quote x) (l/transform-free '(quote x) #{} f)))
    (is (= '(forall [x z] (= x x))
           (l/transform-free '(forall [x x] (= x x)) #{} f)))))

(deftest substitution-stops-at-but-not-before-a-shadowing-binder
  (is (= '(let [x _0] x)
         (l/subst-var '(let [x x] x) 'x '_0)))
  (is (= '(forall [x Nat] (let [x x] x))
         (l/subst-var '(forall [x Nat] (let [x x] x)) 'x '_0))))

(deftest substitution-handles-namespaced-options-and-defaults
  (is (= '(let [{:keys [foo/x]} m] x)
         (l/subst-var '(let [{:keys [foo/x]} m] x) 'x 'z)))
  (is (= '(let [{:keys [a] :or {a z}} m] a)
         (l/subst-var '(let [{:keys [a] :or {a x}} m] a) 'x 'z)))
  (is (= '(let [x z {:keys [a] :or {a x}} m] a)
         (l/subst-var '(let [x x {:keys [a] :or {a x}} m] a) 'x 'z))))

(defn- calls
  "Every symbol in a lowered form, to see what the checker is asked to read."
  [form]
  (set (filter symbol? (tree-seq coll? seq form))))

(deftest doseq-lowers-to-the-first-next-loop-it-means
  (let [names (fn [form] (set (map name (calls (l/lower form)))))]
    (testing "no host's chunk primitives reach the checker"
      (is (not-any? #(re-find #"chunk" %) (names '(doseq [x xs] (inc x)))))
      (is (not-any? #(re-find #"chunk" %) (names '(clojure.core/doseq [x xs] (inc x))))))
    (testing "it walks with next"
      (is (contains? (names '(doseq [x xs] (inc x))) "next")))
    (testing "every group and modifier is read"
      (let [ns (names '(doseq [x xs :let [y (inc x)] :when (pos? y) :while (odd? y) z zs]
                         (+ y z)))]
        (is (every? ns ["xs" "zs" "inc" "pos?" "odd?" "+"]))
        (is (not-any? #(re-find #"chunk" %) ns))))
    (testing "a local named doseq is a call"
      (is (= :invoke (:op (binding [l/*locals* '#{doseq}] (l/lower '(doseq 1)))))))))

(deftest a-destructured-loop-binding-is-one-slot
  (testing "as clojure.core/loop does: the loop binds the value, and its body destructures it"
    (let [ast (l/lower '(loop [[a & more] [1 2 3] n 0] (if a (recur more (+ n a)) n)))]
      (is (= 2 (count (:bindings ast))))
      (is (= 'n (first (second (:bindings ast)))))
      (is (= :let (:op (:body ast)))))))
