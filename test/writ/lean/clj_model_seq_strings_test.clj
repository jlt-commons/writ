(ns writ.lean.clj-model-seq-strings-test
  "seq and empty? on strings outside the Basic Multilingual Plane. Whether `(seq s)` is nil
  depends only on whether s is empty, so the model answers `empty?` and `(if (seq s) ..)` for
  every string; it still makes no claim on a string's elements or count past the BMP, where
  Jolt (code points) and the JVM (UTF-16 units) differ."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model-support :as s :refer [run-op]]
            [writ.spec-demo.kernel-strings]))

(def ^:private srcs
  '{present (fn [s] (if (seq s) 1 0))
    present-when (fn [s] (when (seq s) 1))
    present-not (fn [s] (if (not (seq s)) 0 1))
    present-in (fn [s] (if (let [t s] (and (string? t) (seq t))) 1 0))
    blank (fn [s] (empty? s))
    seq-bool (fn [s] (boolean (seq s)))
    seq-count (fn [s] (count (seq s)))
    len (fn [s] (count s))})

(def ^:private types '{present Int present-when (Option Int) present-not Int present-in Int blank Bool seq-bool Bool seq-count Int len Int})

(defn- setup [f]
  (s/setup
   (fn []
     (doseq [[k src] srcs]
       (b/define-modelled! k '[s :- String] (types k) src 'writ.lean.clj-model-seq-strings-test))
     (f))))

(use-fixtures :once setup)

(def ^:private bmp ["" "a" "abc" (str (char 65535))])
(def ^:private non-bmp ["😀" "a😀" "😀b" "a😀b" "😀😀"])
(def ^:private strings (into bmp non-bmp))

(deftest jolt-on-strings-past-the-bmp
  (testing "seq is nil only on the empty string, as everywhere"
    (is (= [nil true true] [(seq "") (boolean (seq "😀")) (empty? "")]))
    (is (not (empty? "😀"))))
  (testing "Jolt's elements and count are code points (the JVM: UTF-16 units), so the model makes no claim on them"
    (is (= [\a \😀] (vec "a😀")))
    (is (= 2 (count "a😀")))
    (is (neg? (compare \uFFFF \😀)) "a char compares by code point")
    (is (pos? (compare (str \uFFFF) "😀")) "while a string compares by UTF-16 units")))

(deftest ops-on-strings-past-the-bmp
  (doseq [[k args expected]
          [["CljM.emptyQ" [""] true] ["CljM.emptyQ" ["a"] false] ["CljM.emptyQ" ["😀"] false]
           ["CljM.emptyQ" ["a😀"] false] ["CljM.seq" [""] nil] ["CljM.seq" ["😀"] :none]
           ["CljM.count" ["😀"] :none] ["CljM.first" ["a😀"] :none]]]
    (is (m/strict= expected (apply run-op k args)) (str k " " (pr-str args)))))

(deftest seq-truthiness-and-empty?-are-faithful-on-every-string
  (doseq [k '[present present-when present-not present-in blank seq-bool]]
    (let [{:keys [counts] :as r} (s/check-model k (eval (srcs k)) (map vector strings))]
      (is (zero? (:model-bug counts)) (str k " " (pr-str r)))
      (is (= (count strings) (:agree counts)) (str k " " (pr-str r))))))

(deftest seq-as-a-value-and-count-stay-unclaimed-past-the-bmp
  (doseq [k '[seq-count len]]
    (let [{:keys [counts] :as r} (s/check-model k (eval (srcs k)) (map vector strings))]
      (is (zero? (:model-bug counts)) (str k " " (pr-str r)))
      (is (= (count bmp) (:agree counts)) (str k " " (pr-str r)))
      (is (= (count non-bmp) (:no-claim counts)) (str k " " (pr-str r))))))

;; ── Laws ────────────────────────────────────────────────────────────────────────────────

(def ^:private K 'writ.spec-demo.kernel-strings)

(defn- check [prop]
  (kl/ensure-session!)
  (kl/check-law K 'law prop {} {:budget-ms 600000}))

(deftest laws-on-emptiness-are-kernel-checked-for-every-string
  (doseq [prop '[(forall [s String] (= (writ.spec-demo.kernel-strings/present? s) (not (= s ""))))
                 (forall [s String] (= (writ.spec-demo.kernel-strings/blank-str? s) (= s "")))
                 (forall [s String] (= (nil? (writ.spec-demo.kernel-strings/token-or-nil s)) (= s "")))
                 ;; seq's value as the law's conclusion: only its truthiness counts
                 (forall [s String] (let [t (writ.spec-demo.kernel-strings/token-or-nil s)] (if (nil? t) true (seq t))))]]
    (let [r (check prop)]
      (is (= :checked (:kernel r)) (str prop " " (:reason r) " " (:detail r))))))

(deftest laws-the-model-does-not-claim-are-not-checked
  (testing "count is code points on Jolt, UTF-16 units on the JVM: no claim past the BMP"
    (is (not= :checked (:kernel (check '(forall [s String] (= (writ.spec-demo.kernel-strings/len (str s "😀"))
                                                                 (inc (writ.spec-demo.kernel-strings/len s)))))))))
  (testing "a law that is false"
    (is (not= :checked (:kernel (check '(forall [s String] (= (writ.spec-demo.kernel-strings/present? s) (= s "")))))))))
