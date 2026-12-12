(ns writ.spec-demo.ev-outside-driver
  "A driver of ev-outside's steps that is not in ev-outside: it starts the counter twice,
  an order the graph does not have."
  (:require [writ.spec-demo.ev-outside :as t]))

(defn go
  "Starts, then starts again."
  [x]
  (let [[_ n] (t/start x)]
    (t/start n)))
