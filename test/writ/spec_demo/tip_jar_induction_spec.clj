(ns writ.spec-demo.tip-jar-induction-spec
  "The tip jar, `settled` proved by induction rather than by a model check: it holds
  of every state of the vars' shapes, not only those the runs reach, so each tip and
  each action the jar's agent runs keeps it."
  (:require [writ.spec :refer [spec graph on vars invariant ann]]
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
