(ns writ.order-test
  "A check's report depends only on the spec and the code: running the same
  checks in another order, or again, in one process gives the same reports,
  timings aside."
  (:require [clojure.data :as data]
            [clojure.test :refer [deftest is testing]]
            [clojure.walk :as walk]
            [writ.spec :as spec]))

(def ^:private checks
  "One of each kind: a behaviour graph, a termination proof, a call graph, a
  totality law the spec requires proved, a composed component, a loop
  lemma, and laws the kernel checks."
  [['writ.spec-demo.onboarding-spec {:seed 42}]
   ['writ.spec-demo.termination-square-spec {:seed 42}]
   ['writ.spec-demo.signal-spec {:seed 42}]
   ['writ.spec-demo.total-walk-spec {:seed 42 :adequacy false :require :total}]
   ['writ.spec-demo.shop-spec {:seed 1}]
   ['writ.spec-demo.loop-lemma-spec {:seed 42}]
   ['writ.spec-demo.hatch-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}}]])

(defn- timing? [k]
  (and (keyword? k) (boolean (re-find #"^timings$|^ms$|-ms$" (name k)))))

(defn- without [report drop?]
  (walk/postwalk #(if (map? %) (into (empty %) (remove (comp drop? key)) %) %) report))

(defn- run-all
  "Each check's report, timings aside; with the proof cache on, whether a
  proof came from it aside too, since the first run fills it."
  [order opts]
  (let [drop? (if (false? (:cache opts)) timing? #(or (timing? %) (#{:cached :replayed} %)))]
    (into {} (for [[n o] order] [n (without (spec/check n (merge o opts)) drop?)]))))

(deftest reports-do-not-depend-on-the-checks-run-before
  (doseq [opts [{:cache false :parallel false} {}]]
    (let [forward (run-all checks opts)
          backward (run-all (reverse checks) opts)
          again (run-all checks opts)]
      (doseq [[n _] checks]
        (testing (str n " " opts)
          (is (= (forward n) (backward n)) (pr-str (take 2 (data/diff (forward n) (backward n)))))
          (is (= (forward n) (again n)) (pr-str (take 2 (data/diff (forward n) (again n))))))))))
