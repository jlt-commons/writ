(ns writ.spec-demo.wallet-overdrawn-spec
  "wallet-spec's graph with the purse it pays into claimed never empty:
  paying one out of a purse of one empties it, so the edge must fail."
  (:require [writ.spec :refer [spec ann graph refine]]))

(spec writ.spec-demo.wallet {:test false :uses [writ.spec-demo.purse-spec]})

(refine Funded [p Int] (<= 1 p 1000))
(refine Unemptied [p Int] (<= 1 p 1000))

(ann pay-one [Funded -> Unemptied])

(graph {:name paying})
