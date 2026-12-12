(ns writ.spec-demo.rank-carrier-spec
  "A ranking whose obligations range over the type of the values at a position, {:done
  Bool}, while `finish` leaves it: from false it goes to [:x 0], [:x 1], .. forever, its
  weak fairness taken at each step, so `eventually-done` is false, and no fair lasso shows
  it within the search's bound.  Every obligation holds of the Bool values, so a rank that
  only asks about them would prove a false property."
  (:require [writ.spec :refer [spec graph on temporal]]
            [writ.spec-demo.rank-carrier :as rc]))

(spec writ.spec-demo.rank-carrier
  "Finish, or drift."
  {:in {:done Bool} :out {}})

(graph
  sys {:finish sys})

(on sys
  {:finish {:when (fn [s] (rc/finishing? s)) :by (fn [s] (rc/finish s)) :fair :weak}})

(temporal eventually-done
  (eventually (fn [s] (rc/done? s)))
  :rank (fn [s] (rc/rank s)))
