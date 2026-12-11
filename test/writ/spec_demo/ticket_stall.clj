(ns writ.spec-demo.ticket-stall
  "Selling a ticket through writ.run, with one step that reads the clock,
  one that reads the run's resources, and one the spec maps to a fn that
  writes an atom: none can be replayed from a recording."
  (:require [writ.run :as run]))

(defn price [{:keys [seat]}]
  [:priced {:seat seat :price (* 10 seat)}])

(defn stamp [order]
  [:stamped (assoc order :at (System/currentTimeMillis))])

(defn tax [order]
  [:taxed (assoc order :rate (:rate run/*resources*))])

(def ^:private sold (atom 0))

(defn tally [order]
  (swap! sold inc)
  [:counted order])

(defn sell [order]
  (run/run 'writ.spec-demo.ticket-stall {:rate 2} order))
