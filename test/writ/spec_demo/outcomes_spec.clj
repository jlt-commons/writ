(ns writ.spec-demo.outcomes-spec
  "Every way withdraw can come out is said."
  (:require [writ.spec :refer [spec data ann law fails]]))

(spec writ.spec-demo.outcomes)

(data Result (Ok Int) Frozen Insufficient)

(ann withdraw [Nat Nat Bool -> Result])

(fails withdraw :Frozen (fn [b a f] f))
(fails withdraw :Insufficient (fn [b a f] (< b a)))

(law ok-takes-the-amount
  (forall [b Nat, a Nat]
    (=> (<= a b) (= [:Ok (- b a)] (withdraw b a false)))))
