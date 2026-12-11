(ns writ.spec-demo.turnstile-spec
  (:require [writ.spec :refer [spec data ann law graph before]]))

(spec writ.spec-demo.turnstile)

(data State Locked Unlocked Broken)
(data Event Coin Push Kick Repair)

(ann step [State Event -> State])

(graph {:name turnstile, :step step, :final [[:Locked]]}
  [:Locked]   {[:Coin] [:Unlocked], [:Kick] [:Broken]}
  [:Unlocked] {[:Push] [:Locked], [:Kick] [:Broken]}
  [:Broken]   {[:Repair] [:Locked]})
(before [:Locked] [:Unlocked])
