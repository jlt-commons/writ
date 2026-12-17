(ns writ.spec-demo.tip-jar-eager-spec
  "The tip jar, claiming the jar is up to date with the count: false, as a send's action
  runs later, and the model check finds the state after a tip whose action is pending."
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

(invariant eager (fn [s v] (= (:total v) (:value (:jar v)))))

(model-check {})
