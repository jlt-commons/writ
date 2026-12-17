(ns writ.spec-demo.tollgate-free-spec
  "The toll gate, claiming a car reaches `admit` with no coin used: false, and the walked
  law over the vars finds the run that breaks it."
  (:require [writ.spec :refer [spec graph on vars ann at]]
            [writ.spec-demo.tollgate :as t]))

(spec writ.spec-demo.tollgate
  "Cars through a gate, one per coin."
  {:in {} :out {}})

(graph
  start {:ready gate}
  gate  {:coin admit}
  admit {:through gate})

(ann gate [Any -> Any])

(on gate {:coin {:by (fn [v _] (t/pay v))}})

(vars {coins Nat, cars Nat})

(at admit (fn [s v] (zero? (:cars v))))
