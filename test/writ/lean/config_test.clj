(ns writ.lean.config-test
  "The meta layer's deadline: work off the clock is not charged to it; the kernel is handed
  it; heartbeats poll it."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.reduce :as kr]
            [writ.lean.config :as config]))

(deftest work-off-the-clock-is-not-charged-to-the-budget
  (testing "inside, there is no deadline, so one that passes meanwhile does not stop the work"
    (binding [config/*deadline* (+ (System/nanoTime) 10000000)]
      (is (= :done (config/off-the-clock #(do (Thread/sleep 30) (config/check-deadline!) :done))))))
  (testing "past the deadline, work off the clock is not started"
    (let [ran (volatile! false)]
      (binding [config/*deadline* (- (System/nanoTime) 1000)]
        (is (thrown? clojure.lang.ExceptionInfo (config/off-the-clock #(vreset! ran true)))))
      (is (false? @ran))))
  (testing "after, the deadline has moved on by the time the work took"
    (binding [config/*deadline* (+ (System/nanoTime) 1000000000)]
      (let [d config/*deadline*]
        (config/off-the-clock #(Thread/sleep 50))
        (is (<= (+ d 50000000) config/*deadline*)))))
  (testing "with no deadline it stays none"
    (is (nil? (config/off-the-clock (fn [] config/*deadline*))))
    (is (nil? config/*deadline*))))

(deftest the-kernel-is-handed-the-deadline
  (let [d (+ (System/nanoTime) 1000000000)]
    (testing "with-deadline binds the meta layer's and the kernel's"
      (is (= [d d] (config/with-deadline d [config/*deadline* kr/*deadline*]))))
    (testing "off the clock, neither has one; after, both have moved on"
      (config/with-deadline d
        (is (= [nil nil] (config/off-the-clock (fn [] [config/*deadline* kr/*deadline*]))))
        (config/off-the-clock #(Thread/sleep 20))
        (is (= config/*deadline* kr/*deadline*))
        (is (<= (+ d 20000000) kr/*deadline*))))
    (testing "a nil deadline keeps the one in force"
      (config/with-deadline d
        (is (= [d d] (config/with-deadline nil [config/*deadline* kr/*deadline*])))))))

(deftest heartbeats-poll-the-deadline
  (testing "past the deadline, a run of heartbeats throws the budget error"
    (let [t (config/with-deadline (- (System/nanoTime) 1)
              (try (dotimes [_ 5000] (config/check-system!)) nil
                   (catch clojure.lang.ExceptionInfo t t)))]
      (is (some? t))
      (is (config/budget-error? t))))
  (testing "with none, they never throw"
    (is (nil? (dotimes [_ 5000] (config/check-system!)))))
  (testing "the kernel's deadline error is a budget error"
    (is (config/budget-error? (ex-info "x" {:kernel/error :deadline})))
    (is (not (config/budget-error? (ex-info "x" {:kernel/error :out-of-fuel}))))
    (is (not (config/budget-error? (RuntimeException. "x"))))))

(deftest a-passed-deadline-stays-passed
  ;; a loop that catches each attempt's failure (a tactic's alternatives, a try of the kernel)
  ;; is stopped at its next heartbeat, not let run on until the next clock read
  (config/with-deadline (- (System/nanoTime) 1)
    (is (thrown? clojure.lang.ExceptionInfo (dotimes [_ 5000] (config/check-system!))))
    (is (thrown? clojure.lang.ExceptionInfo (config/check-system!)) "the very next heartbeat")
    (is (thrown? clojure.lang.ExceptionInfo (dotimes [_ 5000] (kr/check-system!))) "the kernel's")
    (is (thrown? clojure.lang.ExceptionInfo (kr/check-system!)) "its very next heartbeat"))
  (testing "a later deadline not reached is not taken for it"
    (config/with-deadline (+ (System/nanoTime) 60000000000)
      (is (nil? (dotimes [_ 5000] (config/check-system!) (kr/check-system!)))))))
