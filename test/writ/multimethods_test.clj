(ns writ.multimethods-test
  "defmulti with its defmethods in the namespace: read as one fn that
  dispatches with case, each method a branch."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.check :as ck]
            [writ.core :as core]
            [writ.spec :as spec]))

(defn- law-result [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- book-error [forms]
  (try (binding [ck/*affine* false ck/*descend-all* true] (core/check-book forms)) nil
       (catch clojure.lang.ExceptionInfo e (ex-message e))))

(deftest a-closed-multimethod-is-read-as-one-fn
  (is (nil? (book-error '[(defmulti tag :kind)
                          (defmethod tag :a [m] 1)
                          (defmethod tag :b [m] 2)
                          (defn twice [m] (* 2 (tag m)))]))))

(deftest what-writ-does-not-read-is-refused
  (testing "a dispatch value that is not a literal: a class, a symbol"
    (is (re-find #"dispatch value"
                 (str (book-error '[(defmulti f class) (defmethod f String [x] x)])))))
  (testing "a hierarchy"
    (is (re-find #"hierarchy"
                 (str (book-error '[(defmulti f :k :hierarchy h) (defmethod f :a [x] x)])))))
  (testing "a method of a multimethod the namespace does not define"
    (is (re-find #"no `defmulti g`"
                 (str (book-error '[(defmethod g :a [x] x)])))))
  (testing "methods of different arities"
    (is (re-find #"arit"
                 (str (book-error '[(defmulti f :k) (defmethod f :a [x] x) (defmethod f :b [x y] y)])))))
  (testing "a multimethod with no methods"
    (is (re-find #"no methods"
                 (str (book-error '[(defmulti f :k)]))))))

(deftest multimethods-are-checked-and-proved
  (let [r (spec/check 'writ.spec-demo.figures-spec {:seed 42})]
    (is (:ok r) (:message r))
    (doseq [nm '[a-square-is-its-side-squared a-rect-is-width-times-height
                 a-rect-is-labelled-by-the-default a-sum-is-one-more-than-its-parts]]
      (is (= :proved (:status (law-result r nm))) (str nm " " (pr-str (law-result r nm)))))))

(deftest a-missing-method-is-found-before-anything-runs
  (let [r (spec/check 'writ.spec-demo.figures-spec {:seed 42 :target 'writ.spec-demo.figures-missing})]
    (is (not (:ok r)))
    (is (str/includes? (str (get-in r [:static :error])) "does not handle :rect; add a `defmethod area :rect`, or a :default method") (pr-str (:static r)))))
