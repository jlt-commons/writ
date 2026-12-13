(ns writ.spec-demo.route-outside-driver
  "Code of another namespace that drives route-outside: a second driver taking its steps
  backwards, and a fn that updates its var between them."
  (:require [writ.spec-demo.route-outside :as t]))

(defn backwards
  "bump, then start: an order the graph does not have."
  [x]
  (let [[_ w] (t/bump {:n x})]
    (t/start w)))

(defn poke
  "Counts one more in the var, and reads it back."
  []
  (swap! t/total inc)
  @t/total)
