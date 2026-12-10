(ns writ.values-test
  "Effects as values: a pure core that asks for effects and reads replies,
  laws over it driven by replies, and a runner held to only connecting
  the core to the fn that performs the effects."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(deftest drive-runs-a-core-on-replies
  (let [start (fn [n] [:Do [:Ask n] n])
        step (fn [n reply] (if (pos? n) [:Do [:Ask (dec n)] (dec n)] [:Done reply]))]
    (is (= {:result 7 :requests [[:Ask 2] [:Ask 1] [:Ask 0]]}
           (spec/drive (start 2) step (constantly 7))))
    (is (str/includes? (:error (spec/drive [:Do [:Ask 0] 0] (fn [_ _] [:Do [:Ask 0] 0]) (constantly 1)))
                       "did not finish"))))

(deftest a-runner-that-only-connects-passes
  (let [r (spec/check 'writ.spec-demo.vend-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= [:ok] (mapv :status (:runners r))))))

(deftest a-runner-that-does-more-fails
  (let [r (spec/check 'writ.spec-demo.vend-bad-spec {:seed 42})
        m (:message r)]
    (is (not (:ok r)))
    (testing "an effect past the perform fn"
      (is (str/includes? m "runner `writ.spec-demo.vend-shell-bad/checkout!` does :io past `writ.spec-demo.vend-shell-bad/perform!`: checkout! -> println") m))
    (testing "a part it does not connect"
      (is (str/includes? m "runner `writ.spec-demo.vend-shell-bad/checkout!` never calls `writ.spec-demo.vend/step`") m))))
