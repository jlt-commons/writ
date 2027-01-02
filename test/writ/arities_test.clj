(ns writ.arities-test
  "Multi-arity fns: each arity is checked as a fn of its own, and calls go
  to the arity their argument count names."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.check :as ck]
            [writ.core :as core]
            [writ.spec :as spec]))

(defn- law-result [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(deftest a-multi-arity-fn-can-be-checked
  (let [s (spec/scan 'writ.spec-demo.arities)
        row (into {} (map (juxt :name identity)) (:forms s))]
    (is (= :ok (:status (row 'clamp))) (pr-str (:forms s)))
    (testing "an arity that walks a collection needs its type, as a fn of one arity does"
      (is (= :needs-ann (:status (row 'total))))
      (is (str/includes? (:why (row 'total)) "`total` (arity 2)")))))

(deftest each-arity-meets-its-own-signature-and-the-laws-are-proved
  (let [r (spec/check 'writ.spec-demo.arities-spec {:seed 42})]
    (is (:ok r) (:message r))
    (doseq [nm '[clamp-defaults-to-a-band clamp-stays-in-range clamp-keeps-a-value-in-range
                total-starts-at-zero total-adds-the-head total-of-nothing-is-the-accumulator]]
      (is (= :proved (:status (law-result r nm))) (str nm " " (pr-str (law-result r nm)))))))

(deftest an-arity-that-breaks-its-signature-fails-there
  (let [r (spec/check 'writ.spec-demo.arities-spec {:seed 42 :adequacy false
                                                   :target 'writ.spec-demo.arities-bad})]
    (is (not (:ok r)))
    (is (str/includes? (:message r) "`clamp` (arity 1) returns Int but its body has type String")
        (:message r))))

(defn- book-error
  "The book's error for forms, read as a spec's target is: every
  recursion checked to descend, a value usable more than once."
  [forms]
  (try (binding [ck/*affine* false ck/*descend-all* true] (core/check-book forms)) nil
       (catch clojure.lang.ExceptionInfo e (ex-message e))))

(deftest arities-that-call-each-other-are-mutual-recursion
  (is (re-find #"mutually recursive|calls each other"
               (str (book-error '[(defn f ([x] (f x 1)) ([x y] (f x)))])))))

(deftest a-multi-arity-fn-is-read-only-where-it-is-called
  (is (nil? (book-error '[(defn c ([x] (c x 0 10)) ([x lo hi] (max lo (min hi x))))
                          (defn u [y] (c y))])))
  (is (re-find #"used here as a value" (str (book-error '[(defn c ([x] x) ([x y] y))
                                                          (defn u [y] (map c y))]))))
  (is (re-find #"called with 2 argument\(s\), but its arities take 1, 3"
               (str (book-error '[(defn c ([x] x) ([x y z] y)) (defn u [y] (c y y))]))))
  (is (re-find #"variadic arity" (str (book-error '[(defn v ([x] x) ([x & ys] ys))])))))

(deftest each-arity-terminates-on-its-own
  (is (re-find #"does not descend"
               (str (book-error '[(defn g ([x] (g x)) ([x y] y))]))))
  (is (nil? (book-error '[(defn h ([^Int n] (h n 0))
                                 ([^Int n acc] (if (pos? n) (h (dec n) (inc acc)) acc)))]))))

(deftest each-arity-gets-its-own-stand-ins
  (let [r (spec/check 'writ.spec-demo.arities-weak-spec {:seed 42})]
    (is (not (:ok r)))
    (testing "the long arity, which no law pins, is a gap; each arity is judged apart"
      (is (some #(= 'clamp%3 (:fn %)) (:gaps r)) (pr-str (:gaps r)))
      (is (str/includes? (:message r) "`clamp` (arity 3)") (:message r)))))

(deftest an-ensures-on-one-arity-calls-that-arity
  (let [r (spec/check 'writ.spec-demo.arities-ensures-spec {:seed 42})
        l (law-result r 'clamp%1:ensures)]
    (is (:ok r) (:message r))
    (is (contains? #{:proved :passed} (:status l)) (pr-str l))))

(deftest each-arity-has-a-totality-law-that-calls-it
  (let [r (spec/check 'writ.spec-demo.arities-spec {:seed 42 :adequacy false})]
    (doseq [nm '[clamp%1:total clamp%3:total total%1:total total%2:total]]
      (is (contains? #{:proved :tested} (:status (law-result r nm))) (str nm " " (pr-str (law-result r nm)))))))

(deftest an-arity-can-be-a-step-of-the-graph
  (let [r (spec/check 'writ.spec-demo.arities-step-spec {:seed 42 :adequacy false})
        steps (filter #(str/includes? (str (:law %)) "clamp%1") (:laws r))]
    (is (:ok r) (:message r))
    (is (seq steps) (pr-str (map :law (:laws r))))
    (doseq [l steps]
      (is (contains? #{:proved :tested :witnessed} (:status l)) (pr-str l)))))
