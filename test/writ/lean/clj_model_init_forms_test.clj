(ns writ.lean.clj-model-init-forms-test
  "The forms Bakery's and mafia's inits are written in, taken to the kernel (writ-c7d.43,
  writ-c7d.56): a def computed by (set (range ..)), into/for over it, zipmap of it and
  (repeat x) or its own image. A true law about them is kernel-checked and a false one is
  refused."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.bakery-wide]
            [writ.spec-demo.quint-mafia]))

(use-fixtures :once core-support/isolated-session)

(defn- check [law prop]
  (kl/ensure-session!)
  (:kernel (kl/check-law 'writ.spec-demo.bakery-wide law prop {} {})))

(def ^:private ps 'writ.spec-demo.bakery-wide/processes)

(deftest a-map-built-by-for-over-a-computed-set
  (let [built (list 'into {} (list 'for ['i ps] '[i {:id i :max 0}]))]
    (is (= :checked (check 'for-true (list '= '{1 {:id 1 :max 0} 2 {:id 2 :max 0}} built))))
    (is (= :not-checked (check 'for-false (list '= '{1 {:id 1 :max 0} 2 {:id 1 :max 0}} built))))
    (is (= :not-checked (check 'for-count (list '= 3 (list 'count built)))))))

(deftest zipmap-of-a-computed-set
  (testing "with (repeat x)"
    (is (= :checked (check 'rep-true (list 'forall '[x Int] (list '= (list 'get (list 'zipmap ps '(repeat x)) 2) 'x)))))
    (is (= :not-checked (check 'rep-false (list 'forall '[x Int] (list '= (list 'get (list 'zipmap ps '(repeat x)) 3) 'x))))))
  (testing "with its own image"
    (let [z (list 'zipmap ps (list 'map 'inc ps))]
      (is (= :checked (check 'img-true (list '= '{1 2 2 3} z))))
      (is (= :not-checked (check 'img-false (list '= '{1 2 2 2} z))))
      (is (= :not-checked (check 'img-swapped (list '= '{1 3 2 2} z)))))))

(deftest the-inits-themselves
  (testing "bakery-wide's init: every process at :l11, no flag, number or output"
    (let [s '(second (writ.spec-demo.bakery-wide/init nil))]
      (is (= :checked (check 'bk-init (list '= '{:system {1 {:id 1 :max 0 :pc [:l11 1 :none]} 2 {:id 2 :max 0 :pc [:l11 1 :none]}}
                                                 :flag {1 0 2 0} :num {1 0 2 0} :op {1 :nop 2 :nop}}
                                            s))))
      (is (= :not-checked (check 'bk-init-false (list '= :critical (list 'get-in s [:op 1])))))))
  (testing "mafia's start: the players named are the mafia"
    (let [role (fn [m p] (list 'get-in (list 'writ.spec-demo.quint-mafia/start m) [:players p :role]))]
      (is (= :checked (check 'mf-mafia (list '= :mafia (role :max "max")))))
      (is (= :checked (check 'mf-citizen (list '= :citizen (role :max "mahtab")))))
      (is (= :not-checked (check 'mf-false (list '= :citizen (role :max "max"))))))))
