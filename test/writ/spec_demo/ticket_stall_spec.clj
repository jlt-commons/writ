(ns writ.spec-demo.ticket-stall-spec
  "ticket-stall's graph: price, stamp the time, add the tax rate, count
  the sale (count is the target's `tally`)."
  (:require [writ.spec :refer [spec graph step]]))

(spec writ.spec-demo.ticket-stall
  {:in    {:seat Int}
   :out   {:sold {:seat Int, :price Int, :at Int, :rate Int}}
   :entry sell})

(graph
  price {:priced stamp}
  stamp {:stamped tax}
  tax   {:taxed count}
  count {:counted :sold})

(step count tally)
