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
  composed component, a loop lemma, and a totality law the spec requires
  proved, which it is not, with laws the kernel checks."
  [['writ.spec-demo.onboarding-spec {:seed 42}]
   ['writ.spec-demo.termination-square-spec {:seed 42}]
   ['writ.spec-demo.signal-spec {:seed 42}]
   ['writ.spec-demo.shop-spec {:seed 1}]
   ['writ.spec-demo.loop-lemma-spec {:seed 42}]
   ['writ.spec-demo.total-walk-spec {:seed 42 :adequacy false :require :total :kernel {}}]])

(defn- timing? [k]
  (and (keyword? k) (boolean (re-find #"^timings$|^ms$|-ms$" (name k)))))

(defn- without [report drop?]
  (walk/postwalk #(if (map? %) (into (empty %) (remove (comp drop? key)) %) %) report))

(defn- run-all
  "Each check's report, timings aside; with the proof cache on, whether a
  proof or the kernel's outcome came from it aside too, since the first run fills it."
  [order opts]
  (let [drop? (if (false? (:cache opts)) timing? #(or (timing? %) (#{:cached :replayed :kernel-cache} %)))]
    (into {} (for [[n o] order] [n (without (spec/check n (merge o opts)) drop?)]))))

(defn- same-reports [a b]
  (doseq [[n _] checks]
    (testing n
      (is (= (a n) (b n)) (pr-str (take 2 (data/diff (a n) (b n))))))))

(deftest reports-do-not-depend-on-the-checks-run-before
  (testing "without the proof cache, sequentially: forward, backward, and forward again"
    (let [opts {:cache false :parallel false}
          forward (run-all checks opts)]
      (same-reports forward (run-all (reverse checks) opts))
      (same-reports forward (run-all checks opts))))
  (testing "with the cache and in parallel, as a check runs by default"
    (same-reports (run-all checks {}) (run-all (reverse checks) {}))))
