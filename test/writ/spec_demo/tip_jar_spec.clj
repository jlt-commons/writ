(ns writ.spec-demo.tip-jar-spec
  "The tip jar as the environment drives it: tips come in, and the jar's agent runs the
  actions they send it, one at a time, in the order they were sent.  `settled` is
  inductive: what the count is ahead of the jar by is what the jar's pending actions add."
  (:require [writ.spec :refer [spec graph on vars invariant ann model-check]]
            [writ.spec-demo.tip-jar :as t]))

(spec writ.spec-demo.tip-jar
  "Tips of 1 or 2 until 3 have been taken."
  {:in {} :out {}})

(graph
  start  {:ready system}
  system {:tip system, :closed system})

(ann system [Any -> Any])

(on system {:with {n #{1 2}}}
  {:tip    {:when (fn [_ _] (t/open?)) :by (fn [v {:keys [n]}] (t/tip v n))}
   :closed {:when (fn [_ _] (not (t/open?)))}})

(vars {total Nat, jar (Agent Nat {+ [Nat]})})

(defn owed [jar] (reduce + 0 (map second (:pending jar))))

;; the count is the jar's sum and what its pending actions will add
(invariant settled (fn [s v] (= (:total v) (+ (:value (:jar v)) (owed (:jar v))))))

(model-check {})
