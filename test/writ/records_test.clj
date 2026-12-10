(ns writ.records-test
  "defrecord: a record of fields is read as its constructors, and a spec's
  `record-type` gives the fields their types."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.check :as ck]
            [writ.core :as core]
            [writ.spec :as spec]))

(defn- law-result [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(defn- book-error [forms]
  (try (binding [ck/*affine* false ck/*descend-all* true] (core/check-book forms)) nil
       (catch clojure.lang.ExceptionInfo e (ex-message e))))

(deftest a-record-of-fields-is-read-as-its-constructors
  (is (nil? (book-error '[(defrecord Point [x y])
                          (defn mirror [p] (->Point (:y p) (:x p)))
                          (defn of-map [m] (map->Point m))])))
  (is (re-find #"`->Point` takes 2 argument\(s\) but is passed 1"
               (str (book-error '[(defrecord Point [x y]) (defn bad [p] (->Point p))])))))

(deftest a-record-with-methods-is-refused
  (is (re-find #"fields only"
               (str (book-error '[(defrecord Point [x y] Object (toString [_] "p"))])))))

(deftest a-record-type-is-built-and-checked
  (let [r (spec/check 'writ.spec-demo.points-spec {:seed 42})]
    (is (:ok r) (:message r))
    (testing "generated values are Points"
      (let [xs (spec/sample 'writ.spec-demo.points-spec/Point {} 20)]
        (is (every? #(spec/record-of? % "Point") xs) (pr-str (map type xs)))))
    (testing "field laws are proved; constructor laws are tested"
      (is (= :proved (:status (law-result r 'shift-moves-x))))
      (is (= :proved (:status (law-result r 'shift-keeps-y))))
      (is (contains? #{:proved :tested} (:status (law-result r 'mirror-twice-is-the-point)))))
    (testing "the constructors are signed by the record, and no gap is asked of them"
      (is (not-any? #(contains? '#{->Point map->Point} (:fn %)) (:gaps r)))
      (is (empty? (get-in r [:unspecified]))))))

(deftest a-map-that-looks-like-a-record-is-not-one
  (let [r (spec/check 'writ.spec-demo.points-spec {:seed 42 :target 'writ.spec-demo.points-bad})]
    (is (not (:ok r)))
    (is (str/includes? (:message r) "`shift` returns Point") (:message r))))

(deftest record-fields-must-match-the-defrecord
  (testing "the spec's fields are the defrecord's, in its order"
    (let [r (spec/check 'writ.spec-demo.points-wrong-spec {:seed 42})]
      (is (not (:ok r)))
      (is (str/includes? (:message r) "`record-type Point` gives fields [x], but the defrecord's are [x y]")
          (:message r))))
  (testing "each field has a type"
    (is (re-find #"\[x T, y T\]"
                 (str (try (macroexpand-1 '(writ.spec/record-type Point [x])) nil
                           (catch Throwable e (ex-message e))))))))
