(ns writ.lean.config-test
  "The meta layer's deadline: work off the clock is not charged to it."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.config :as config]))

(deftest work-off-the-clock-is-not-charged-to-the-budget
  (testing "inside, there is no deadline, so a passed one does not stop the work"
    (binding [config/*deadline* (- (System/nanoTime) 1000)]
      (is (= :done (config/off-the-clock #(do (config/check-deadline!) :done))))))
  (testing "after, the deadline has moved on by the time the work took"
    (binding [config/*deadline* (+ (System/nanoTime) 1000000000)]
      (let [d config/*deadline*]
        (config/off-the-clock #(Thread/sleep 50))
        (is (<= (+ d 50000000) config/*deadline*)))))
  (testing "with no deadline it stays none"
    (is (nil? (config/off-the-clock (fn [] config/*deadline*))))
    (is (nil? config/*deadline*))))
