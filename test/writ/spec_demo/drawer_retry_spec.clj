(ns writ.spec-demo.drawer-retry-spec
  "drawer-retry's loop passes its input on as it was, but takes a try each
  round, so what reaches poll is not only what start hands it: this `at`
  holds on the first visit and fails on the second."
  (:require [writ.spec :refer [spec graph vars at]]))

(spec writ.spec-demo.drawer-retry {:in {:n Int} :out {:done Any}})

(graph
  start {:ok poll}
  poll  {:again poll, :ok :done})

(vars {tries Nat})

(at poll (fn [s v] (= 3 (:tries v))))
