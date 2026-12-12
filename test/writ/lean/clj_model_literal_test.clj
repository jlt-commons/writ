(ns writ.lean.clj-model-literal-test
  "A shared literal (writ.lean.clj-model.literal): the kernel term built directly from a
  Clojure value is the one `encode` elaborates (definitionally equal, checked by the kernel),
  and a value is defined once per env, under a name its encoding determines."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.kernel.tc :as ktc]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.literal :as lit]
            [writ.lean.clj-model-support :as s]
            [writ.lean.surface.elaborate :as elab]))

(use-fixtures :once s/setup)

(defn- elaborated [x] (elab/elaborate-in-context (a/env) {} (m/encode x) nil))

(defrecord Pt [x y])

(def samples
  [5 -3 0 Long/MAX_VALUE Long/MIN_VALUE 10000000000000000000000N -10000000000000000000000N
   "ab" "" "é" :k :a/b 'sy 'a/b true false nil 1.5 -0.0 \a
   [1 2] '(1 2) (seq [1 2]) () [] {} #{} {:a 1 :b [2]} #{:x :y} (first {:a 1})
   (->Pt 1 2) [{:rm {:rm1 :working}} #{[:prepared :rm1]}]])

(deftest the-direct-term-is-the-elaborated-one
  (doseq [x samples]
    (testing (pr-str x)
      (is (ktc/def-eq? (ktc/mk-tc (a/env)) (lit/value-expr x) (elaborated x))))))

(deftest a-value-is-defined-once-under-the-name-of-its-encoding
  (let [x [[1 2] [3 {:a #{:b}}]]
        n1 (lit/shared! x)
        n2 (lit/shared! (into [] x))]
    (is (= n1 n2))
    (is (some? (env/lookup (a/env) (name/from-string n1))))
    (testing "values that print alike but encode apart get names of their own"
      (is (not= (lit/shared! '(1 2)) (lit/shared! (seq [1 2]))))
      (is (not= (lit/shared! [1 2]) (lit/shared! (first {1 2})))))
    (testing "the constant's value is the value's term"
      (let [ci (env/lookup (a/env) (name/from-string n1))]
        (is (ktc/def-eq? (ktc/mk-tc (a/env)) (:value ci) (elaborated x)))))))

(deftest a-value-with-no-model-is-refused
  (is (thrown? clojure.lang.ExceptionInfo (lit/shared! [(Object.)])))
  (is (thrown? clojure.lang.ExceptionInfo (lit/shared! [##NaN]))))
