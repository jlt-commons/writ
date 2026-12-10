(ns writ.spec-demo.outcomes-unsaid-spec
  "withdraw's spec, silent on when it returns Frozen."
  (:require [writ.spec :refer [spec data ann law fails]]))

(spec writ.spec-demo.outcomes)

(data Result (Ok Int) Frozen Insufficient)

(ann withdraw [Nat Nat Bool -> Result])

(fails withdraw :Insufficient (fn [b a f] (and (not f) (< b a))))

(law ok-takes-the-amount
  (forall [b Nat, a Nat]
    (=> (<= a b) (= [:Ok (- b a)] (withdraw b a false)))))
