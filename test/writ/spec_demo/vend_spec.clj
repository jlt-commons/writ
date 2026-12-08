(ns writ.spec-demo.vend-spec
  "The checkout's core as values, its laws driven by replies, and the runner that connects it."
  (:require [writ.spec-demo.vend-shell :as shell]
            [writ.spec :refer [spec data ann law runner drive]]))

(spec writ.spec-demo.vend)

(data Req (Reserve String Nat) (Charge String Nat))
(data Phase (Reserving String Nat) (Charging Nat))
(data Outcome (Paid Nat) OutOfStock PaymentDown)
(data Step (Do Req Phase) (Done Outcome))

(ann start [String Nat String Nat -> Step])
(ann step [Phase Keyword -> Step])

(runner shell/checkout! {:start start :step step :perform shell/perform!})

(law pays-when-every-effect-succeeds
  (forall [s String q Nat c String a Nat]
    (= [:Paid a] (:result (drive (start s q c a) step (fn [req] :ok))))))

(law reserves-then-charges
  (forall [s String q Nat c String a Nat]
    (= [[:Reserve s q] [:Charge c a]] (:requests (drive (start s q c a) step (fn [req] :ok))))))

(law a-failed-charge-answers-payment-down
  (forall [s String q Nat c String a Nat]
    (= [:PaymentDown]
       (:result (drive (start s q c a) step (fn [req] (if (= :Charge (first req)) :down :ok)))))))

(law no-stock-charges-nothing
  (forall [s String q Nat c String a Nat]
    (= [[:Reserve s q]] (:requests (drive (start s q c a) step (fn [req] :none))))))
