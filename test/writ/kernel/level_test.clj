(ns writ.kernel.level-test
  "Universe levels against Lean's C++ kernel: fixtures/levels.edn records
  lean::is_geq executed on each case (from Ansatz, Apache 2.0)."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]))

(defn- decode [form]
  (if (= :zero form)
    l/zero
    (let [[tag a b] form]
      (case tag
        :param (l/param (n/from-string a))
        :succ (l/succ (decode a))
        :max (l/max (decode a) (decode b))
        :imax (l/imax (decode a) (decode b))))))

(deftest geq-agrees-with-leans-kernel
  (let [corpus (edn/read-string (slurp "test/writ/kernel/fixtures/levels.edn"))]
    (doseq [{:keys [id lhs rhs reference-geq]} (:cases corpus)]
      (testing (str id)
        (is (= reference-geq (l/geq? (decode lhs) (decode rhs))))))))

(deftest equivalence-is-up-to-normal-form
  (let [u (l/param (n/from-string "u")), v (l/param (n/from-string "v"))]
    (is (l/equivalent? (l/max-raw u v) (l/max-raw v u)))
    (is (l/equivalent? (l/max-raw u u) u))
    (is (l/equivalent? (l/succ (l/max-raw u v)) (l/max-raw (l/succ v) (l/succ u))))
    (is (not (l/equivalent? u v)))
    (testing "an explicit level kept beside a parameter, subsumed by a larger offset"
      (is (not (l/equivalent? (l/max-raw (l/from-nat 1) u) u)))
      (is (= (l/succ u) (l/normalize (l/max-raw (l/succ u) (l/from-nat 1)))))
      (is (l/geq? (l/max-raw (l/succ u) (l/from-nat 1)) (l/from-nat 1))))
    (is (= 3 (l/to-nat (l/from-nat 3))))
    (is (= (l/succ v) (l/instantiate (l/succ u) {(n/from-string "u") v})))))

(deftest names-read-and-compare-as-leans
  (is (= "Nat.succ" (str (n/from-string "Nat.succ"))))
  (is (= (n/from-string "Nat.succ") (n/mk-str (n/mk-str n/anonymous "Nat") "succ")))
  (is (n/num? (n/from-string "a.1")))
  (is (neg? (n/compare-names (n/from-string "a") (n/from-string "a.b"))))
  (is (neg? (n/compare-names (n/from-string "a.1") (n/from-string "a.b"))))
  (is (= "x_1" (str (n/append-after (n/from-string "x") 1)))))
