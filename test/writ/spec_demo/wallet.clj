(ns writ.spec-demo.wallet
  "A workflow on the purse component: one pays a fixed positive amount,
  meeting spend's :requires; the other passes its amount on, zero
  included, and does not."
  (:require [writ.spec-demo.purse :as purse]))

(defn pay-one [p]
  (purse/spend p 1))

(defn pay [p amt]
  (purse/spend p amt))
