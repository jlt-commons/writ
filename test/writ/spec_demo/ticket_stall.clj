(ns writ.spec-demo.ticket-stall
  "Selling a ticket through writ.run, with one step that reads the clock
  and one that reads the run's resources: neither can be replayed from
  a recording."
  (:require [writ.run :as run]))

(defn price [{:keys [seat]}]
  [:priced {:seat seat :price (* 10 seat)}])

(defn stamp [order]
  [:stamped (assoc order :at (System/currentTimeMillis))])

(defn tax [order]
  [:taxed (assoc order :rate (:rate run/*resources*))])

(defn sell [order]
  (run/run 'writ.spec-demo.ticket-stall {:rate 2} order))
