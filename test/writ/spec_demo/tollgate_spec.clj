(ns writ.spec-demo.tollgate-spec
  "The toll gate's laws over its vars at `admit`, a step a coin from outside leads to: what
  reaches it is walked, and each walked step keeps the vars it was entered with and left,
  so its `at`, `when` and `ensures` over them are checked on the runs."
  (:require [writ.spec :refer [spec graph on vars ann at when ensures]]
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

;; a car reaches the gate only after a coin it has not used
(at admit (fn [s v] (> (:coins v) (:cars v))))

;; it lets the car through only while a coin is unused
(when admit {:through (fn [s s' v] (pos? (- (:coins v) (:cars v))))})

;; and counts it
(ensures admit {:through (fn [s s' v v'] (= (:cars v') (inc (:cars v))))})
