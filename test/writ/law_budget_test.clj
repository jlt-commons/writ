(ns writ.law-budget-test
  "A law whose trials share one search budget (writ.spec.state-search/with-budget): once a
  trial spends it, every later one stops too, whatever its input. The law is inconclusive on
  the input the budget ran out on, not on the smallest one shrinking finds, which only ran
  out because the budget was already gone (writ-c7d.109)."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.laws :as laws]
            [writ.spec.state-search :as ss]))

(defn burn
  "Spend n hundred heartbeats of the law's budget for sampled runs; true, or a stop as a
  sampled run's is (writ.spec.behaviour-run/sampled-walks)."
  [n]
  (try (ss/spending #(ss/spend! (* 100 n)))
       true
       (catch clojure.lang.ExceptionInfo ex
         (if (ss/budget-stop? ex)
           (throw (ex-info (str "from " n " it " brun/search-cut-off-note ", nor its sampled runs: " (ex-message ex))
                           {:writ/cut-off true}))
           (throw ex)))))

(defn- ctx [beats]
  {:ev (laws/evaluator 'writ.law-budget-test) :tenv {} :search {:max-heartbeats beats}})

(defn- run [law beats]
  (brun/inconclusive (laws/test-law (ctx beats) {:name 'l :prop law} {:trials 100 :seed 7 :max-size 50}) nil))

(deftest a-budget-stop-names-the-input-it-ran-out-on
  (let [r (run '(forall [n Nat] (writ.law-budget-test/burn n)) 20000)
        [_ n] (re-find #"^from (\d+) it" (str (:why r)))]
    (is (= :inconclusive (:status r)) (pr-str r))
    (testing "not shrunk: the input is the one whose trial spent the last of the budget"
      (is (some? n) (:why r))
      (is (pos? (parse-long n)) (:why r)))
    (testing "and it says the budget is the law's trials', not this input's alone"
      (is (str/includes? (:why r) "trials before it") (:why r)))))

(deftest a-real-failure-after-a-budget-stop-is-still-a-failure
  ;; past the budget every search stops, but a trial that needs none still fails
  (let [r (run '(forall [n Nat] (and (< n 30) (writ.law-budget-test/burn n))) 20000)]
    (is (= :failed (:status r)) (pr-str r))
    (is (= 30 (get-in r [:counterexample 'n])))))

(deftest a-law-within-its-budget-is-tested
  (is (= :tested (:status (run '(forall [n Nat] (writ.law-budget-test/burn n)) 100000000)))))
