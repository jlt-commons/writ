(ns writ.split-test
  "writ.spec/split proposes where a behaviour graph can be cut: a part
  with one entry becomes a nested spec, and the outer graph names it as
  one step."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-split :as split]))

(deftest a-part-with-one-entry-is-a-cut
  (let [[p :as ps] (spec/split 'writ.spec-demo.ticket-desk-spec)]
    (is (= 1 (count ps)) "reserve's region is the whole graph, issue's is one step")
    (is (= '[pay issue] (:steps p)))
    (is (= [:refused :booked] (:out p)))
    (is (str/includes? (:nested p) "{:out [:refused :booked], :in {:seat Int, :paid Int}}") (:nested p))
    (is (str/includes? (:nested p) "  pay   {:paid issue, :short :refused}\n  issue {:issued :booked})") (:nested p))
    (is (str/includes? (:outer p) "reserve                        {:held writ.spec-demo.ticket-desk.pay, :taken :refused}")
        (:outer p))
    (is (= '[outcomes pay] (take 2 (first (:moves p)))) "what is said of a moved step moves with it")
    (is (str/includes? (first (:todo p)) "move the code of `pay`, `issue` into `writ.spec-demo.ticket-desk.pay`"))))

(deftest the-proposed-specs-hold-together
  (let [[p] (spec/split 'writ.spec-demo.ticket-desk-spec)]
    (binding [*ns* *ns*]
      (load-string (:nested p)))
    (let [inner (get @spec/registry 'writ.spec-demo.ticket-desk.pay-spec)]
      (is (empty? (bgraph/graph-errors inner #{'pay 'issue})) "the nested graph is sound on its own"))
    (let [outer (assoc (get @spec/registry 'writ.spec-demo.ticket-desk-spec)
                       :behaviour-graph (mapv vec (partition 2 (rest (read-string (:outer p)))))
                       :behaviour-outcomes [])]
      (is (empty? (bgraph/graph-errors outer #{'reserve})) (pr-str (bgraph/graph-errors outer #{'reserve}))))))

(deftest a-loop-s-region-is-the-part-its-entry-dominates
  (let [e {:behaviour-graph '[[a {:ok b}] [b {:ok c, :again b}] [c {:ok d, :back b}] [d {:ok :done}]]
           :out {:done nil}}]
    (is (= '[{:entry b :steps [b c d]} {:entry c :steps [c d]}] (split/regions e)))))
