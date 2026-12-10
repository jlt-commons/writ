(ns writ.fakes-test
  "A shell run against fakes of its effect fns: laws over what it called,
  and the answer it gives when each fake fails."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.spec :as spec]))

(deftest shell-laws-and-faults-that-hold-pass
  (let [r (spec/check 'writ.spec-demo.kiosk-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= [:ok :ok] (mapv :status (:shell r))))))

(deftest a-shell-that-breaks-them-fails
  (let [r (spec/check 'writ.spec-demo.kiosk-bad-spec {:seed 42})
        m (:message r)]
    (is (not (:ok r)))
    (testing "a shell law, with the calls the run made"
      (is (str/includes? m "shell law `reserves-then-charges-once` fails for [sku ") m)
      (is (str/includes? m "calls: (writ.spec-demo.kiosk-shell-bad/charge! ") m))
    (testing "a fault the shell does not answer"
      (is (str/includes? m "with `writ.spec-demo.kiosk-shell-bad/charge!` failing, (shell/checkout") m)
      (is (str/includes? m "threw; answer [:PaymentDown ...] instead") m))))

(deftest an-effect-no-fake-replaces-is-refused
  (let [r (spec/check 'writ.spec-demo.kiosk-unfaked-spec {:seed 42})
        m (:message r)]
    (is (not (:ok r)))
    (is (str/includes? m "shell law `reserves-then-charges-once` would do :io: checkout -> reserve! -> spit; give `writ.spec-demo.kiosk-shell/reserve!` a fake") m)))

(deftest malformed-forms-are-refused
  (is (thrown-with-msg? Exception #"takes \(forall \[x Type \.\.\.\] body\)"
        (macroexpand '(writ.spec/shell-law l (shell/checkout 1)))))
  (is (thrown-with-msg? Exception #"takes a map of fn to the tag"
        (macroexpand '(writ.spec/faults l (forall [x Nat] (f x)) {f "down"})))))
