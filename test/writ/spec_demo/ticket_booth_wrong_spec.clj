(ns writ.spec-demo.ticket-booth-wrong-spec
  "A false law over a private fn: its counterexample reads as the law does."
  (:require [writ.spec :refer [spec law]]))

(spec writ.spec-demo.ticket-booth {:test false})

(law issuing-drops-the-seat
  (forall [n Int] (= [:issued {:receipt n}] (issue {:seat n :receipt n}))))
