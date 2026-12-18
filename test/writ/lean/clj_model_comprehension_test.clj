(ns writ.lean.clj-model-comprehension-test
  "`for`, `mapcat` and `(zipmap s (map f s))` in the kernel model of Clojure (writ-c7d.43,
   writ-c7d.56): each row runs the model in the kernel against the same fn on Jolt, over
   ordered and hash-ordered inputs, empty and singleton sets among them. Where Jolt's answer
   depends on an order the model does not know (duplicate keys from a hash-ordered seq), the
   model makes no claim."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model-support :as s]))

(use-fixtures :once s/setup)

(defn- row
  "Run `form` over `params` in the model and on Jolt: no model bug, some agreement."
  [id form params]
  (let [{:keys [counts model-bugs]} (s/run-model-row {:id (keyword "comprehension" (name id)) :form form :params params})]
    (is (zero? (:model-bug counts)) (str id " " (pr-str model-bugs)))
    (is (pos? (:agree counts)) (str id " " counts))
    counts))

(deftest for-is-map-filter-and-mapcat
  (doseq [[id form params]
          [[:one '(for [x xs] (inc x)) '[[xs :ints]]]
           [:when '(for [x xs :when (odd? x)] (* 2 x)) '[[xs :ints]]]
           [:whens '(for [x xs :when (odd? x) :when (pos? x)] x) '[[xs :ints]]]
           [:let '(for [x xs :let [y (inc x)] :when (pos? y)] [x y]) '[[xs :ints]]]
           [:two '(for [x xs y [1 2]] (+ x y)) '[[xs :ints]]]
           [:two-when '(for [x xs :when (odd? x) y ys :when (< x y)] [x y]) '[[xs :ints] [ys :ints]]]
           [:pattern '(for [[k v] m] [v k]) '[[m :kmap]]]
           [:into-map '(into {} (for [i s] [i {:id i :max 0}])) '[[s :intset]]]
           [:count '(count (for [x s :when (odd? x)] x)) '[[s :intset]]]
           [:set '(set (for [x s y s] (+ x y))) '[[s :intset]]]]]
    (row id form params)))

(deftest mapcat-concatenates-each-result
  (doseq [[id form params]
          [[:vec '(mapcat (fn [x] [x x]) xs) '[[xs :ints]]]
           [:nil '(mapcat (fn [x] (when (odd? x) [x])) xs) '[[xs :ints]]]
           [:map '(mapcat (fn [[k v]] (assoc {} v k)) m) '[[m :kmap]]]
           [:set-count '(count (mapcat (fn [x] [x x]) s)) '[[s :intset]]]]]
    (row id form params)))

(deftest a-for-the-model-does-not-cover-is-refused
  (doseq [form ['(fn [xs] (for [x xs :while (odd? x)] x))
                '(fn [xs] (for [x xs :foo (odd? x)] x))
                '(fn [xs] (for [] 1))]]
    (is (thrown-with-msg? Exception #"Refused" (s/define-model! (gensym "for_refused") form 'clojure.core)) (pr-str form))))

(deftest zipmap-of-a-seq-and-its-image
  (doseq [[id form params]
          [[:inc '(zipmap s (map inc s)) '[[s :intset]]]
           [:inc-seq '(zipmap s (map inc s)) '[[s :ints]]]
           [:pair '(zipmap s (map (fn [i] {:id i :pc [:l11 1]}) s)) '[[s :intset]]]
           [:get '(get (zipmap s (map (fn [x] (* x x)) s)) 2) '[[s :intset]]]
           [:keys '(set (keys (zipmap s (map inc s)))) '[[s :intset]]]]]
    (row id form params))
  (testing "a set of 2+ keys: each key meets its own image, in no claimed order"
    (s/define-model! "zip_image" '(fn [s] (zipmap s (map inc s))) 'clojure.core)
    (doseq [xs [#{} #{5} #{1 2} #{1 2 3} (set (range 9)) (set (range 20))]]
      (let [r (m/evaluate (list 'zip_image (m/encode xs)))]
        (is (some? r) (pr-str xs))
        (is (= (zipmap xs (map inc xs)) (:some r)) (pr-str xs)))))
  (testing "values not drawn from the same seq: no claim on a set, as before"
    (is (= :none (s/run-op "CljM.zipmap" #{1 2} [5 6])))))

(deftest duplicate-keys-from-a-hash-ordered-seq-are-no-claim
  ;; [1] and (1) are one key: which one the map keeps, and which value is last, is the hash
  ;; order of #{1 2}
  (let [t '(map (fn [x] (if (odd? x) [x] (list (dec x)))) s)]
    (testing "Jolt keeps one of them"
      (is (= 1 (count (let [t (map (fn [x] (if (odd? x) [x] (list (dec x)))) #{1 2})] (zipmap t (map vector? t)))))))
    (doseq [[nm f] {"zip_dup_image" (list 'fn '[s] (list 'let ['t t] '(zipmap t (map vector? t))))
                    "zip_dup_rep" (list 'fn '[s] (list 'let ['t t] '(zipmap t (repeat 0))))
                    "for_dup_into" (list 'fn '[s] (list 'into {} (list 'for '[x s] '[(if (odd? x) [x] (list (dec x))) x])))}]
      (s/define-model! nm f 'clojure.core)
      (is (nil? (m/evaluate (list (symbol nm) (m/encode #{1 2})))) nm))
    (testing "an ordered seq keeps its first key and its last value, as Jolt does"
      (s/define-model! "zip_dup_vec" '(fn [t] (zipmap t (map vector? t))) 'clojure.core)
      (let [t [[1] '(1)]]
        (is (m/strict= (zipmap t (map vector? t)) (:some (m/evaluate (list 'zip_dup_vec (m/encode t))))))))))
