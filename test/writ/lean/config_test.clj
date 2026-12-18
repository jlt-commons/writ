(ns writ.lean.config-test
  "The meta layer's deadline: work off the clock is not charged to it; the kernel is handed
  it; heartbeats poll it."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.budget :as kr]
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

(deftest the-budget-is-counted-in-heartbeats
  (testing "the meta layer's and the kernel's heartbeats spend one budget"
    (let [hb (config/heartbeats-left 100)]
      (config/with-limits hb nil
        (dotimes [_ 50] (config/check-system!))
        (dotimes [_ 50] (kr/check-system!)))
      (is (= 100 (config/heartbeats-spent hb 100)))
      (testing "one more is past it: the meta layer's budget error, of limit :heartbeats"
        (let [t (config/with-limits hb nil
                  (try (config/check-system!) nil (catch clojure.lang.ExceptionInfo t t)))]
          (is (config/budget-error? t))
          (is (= :heartbeats (config/stop-limit t)))))
      (testing "and every heartbeat after it, the kernel's among them"
        (let [t (config/with-limits hb nil
                  (try (kr/check-system!) nil (catch clojure.lang.ExceptionInfo t t)))]
          (is (= :heartbeats (:kernel/error (ex-data t))))
          (is (= :heartbeats (config/stop-limit t)))))))
  (testing "a check before a tactic or a whnf is a heartbeat too"
    (let [hb (config/heartbeats-left 10)]
      (config/with-limits hb nil (dotimes [_ 10] (config/check-deadline!)))
      (is (= 10 (config/heartbeats-spent hb 10)))
      (is (thrown? clojure.lang.ExceptionInfo (config/with-limits hb nil (config/check-deadline!))))))
  (testing "the same work spends the same heartbeats, however long it takes"
    (let [run (fn [pause]
                (let [hb (config/heartbeats-left 1000)]
                  (config/with-limits hb nil
                    (dotimes [i 20] (when (zero? (mod i 5)) (Thread/sleep pause)) (config/check-system!)))
                  (config/heartbeats-spent hb 1000)))]
      (is (= (run 0) (run 20) 20))))
  (testing "with none bound, heartbeats never run out"
    (is (nil? (dotimes [_ 5000] (config/check-system!) (kr/check-system!))))))

(deftest the-wall-clock-is-a-separate-safety-stop
  (let [t (config/with-limits (config/heartbeats-left 1000000) (- (System/nanoTime) 1)
            (try (dotimes [_ 5000] (config/check-system!)) nil
                 (catch clojure.lang.ExceptionInfo t t)))]
    (is (config/budget-error? t))
    (is (= :wall-clock (config/stop-limit t))))
  (is (= :wall-clock (config/stop-limit (ex-info "x" {:kernel/error :deadline}))))
  (is (nil? (config/stop-limit (ex-info "x" {:kernel/error :out-of-fuel})))))

(deftest work-off-the-clock-spends-no-heartbeats
  (let [hb (config/heartbeats-left 100)]
    (config/with-limits hb nil
      (is (= [nil nil] (config/off-the-clock
                        (fn [] (dotimes [_ 500] (config/check-system!) (kr/check-system!))
                          [kr/*heartbeats* config/*deadline*]))))
      (is (identical? hb kr/*heartbeats*) "the budget is back after it"))
    (is (zero? (config/heartbeats-spent hb 100)) "not even the look before it starts"))
  (testing "past the budget, work off the clock is not started"
    (let [ran (volatile! false) hb (config/heartbeats-left 0)]
      (config/with-limits hb nil (try (config/check-system!) (catch Exception _)))
      (is (thrown? clojure.lang.ExceptionInfo
                   (config/with-limits hb nil (config/off-the-clock #(vreset! ran true)))))
      (is (false? @ran)))))

(deftest work-off-the-clock-inside-a-nested-deadline-moves-the-outer-one
  ;; split/proof binds `(with-deadline nil …)` inside a law's check: work off the clock in it
  ;; (a callee's realized equations, an op's lemmas) must move the check's own deadline, or the
  ;; check is stopped by the clock for time it was not charged
  (let [d (+ (System/nanoTime) 60000000000)]
    (config/with-limits (config/heartbeats-left 100) d
      (config/with-deadline nil (config/off-the-clock #(Thread/sleep 300)))
      (is (>= (- config/*deadline* d) 300000000))
      (is (= config/*deadline* kr/*deadline*)))))
