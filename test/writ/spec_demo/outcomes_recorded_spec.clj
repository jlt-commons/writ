(ns writ.spec-demo.outcomes-recorded-spec
  "withdraw's spec, held to calls recorded from real use."
  (:require [writ.spec :refer [spec data ann law fails recorded]]))

(spec writ.spec-demo.outcomes)

(data Result (Ok Int) Frozen Insufficient)

(ann withdraw [Nat Nat Bool -> Result])

(fails withdraw :Frozen (fn [b a f] f))
(fails withdraw :Insufficient (fn [b a f] (< b a)))

(law ok-takes-the-amount
  (forall [b Nat, a Nat]
    (=> (<= a b) (= [:Ok (- b a)] (withdraw b a false)))))

(recorded "test/writ/spec_demo/outcomes_calls.edn")
