(ns writ.spec-demo.quint-teaching-mutex-spec
  "quint's TeachingConcurrency/mutex.qnt, checked as `quint verify mutex.qnt
  --inductive-invariant=inv` checks it: `inv` is inductive, and it gives `correctness`.
  Its typeOK is the type of the state at system (tmp is an Int here, where typeOK draws it
  from 0 to 2 for Apalache)."
  (:require [writ.spec :refer [spec graph on invariant ann refine model-check]]
            [writ.spec-demo.quint-teaching-mutex :as m]))

(spec writ.spec-demo.quint-teaching-mutex
  "Two processes increment a counter under a lock."
  {:in {} :out {}})

(refine Proc (Or :p1 :p2))
(refine Local {:tmp Int, :stage (Or :start :incrementing :done)})
(refine Locals (Closed {:p1 Local, :p2 Local}))

(graph
  init   {:ready system}
  system {:gets system, :increments system})

(ann system [{:counter Int, :lock (Or :free (Tuple :taken Proc)), :local Locals} -> Any])

(on system {:with {p m/processes}}
  {:gets       {:when (fn [s {:keys [p]}] (m/can-get? s p))       :by (fn [s {:keys [p]}] (m/get-counter s p))}
   :increments {:when (fn [s {:keys [p]}] (m/can-increment? s p)) :by (fn [s {:keys [p]}] (m/increment s p))}})

(defn- done? [s p] (= :done (get-in s [:local p :stage])))

(defn counted
  "counter == processes.filter(p => local_memory.get(p).stage == Done).size()"
  [s]
  (= (:counter s) (count (filter (fn [p] (done? s p)) [:p1 :p2]))))

(defn holder
  "Incrementing implies (lock == Taken(p) and tmp == counter), for each p."
  [s]
  (every? (fn [p] (or (not= :incrementing (get-in s [:local p :stage]))
                      (and (= [:taken p] (:lock s)) (= (:counter s) (get-in s [:local p :tmp])))))
          [:p1 :p2]))

(defn correct
  "correctness: when every process is done, the counter is the number of processes."
  [s]
  (or (not (every? (fn [p] (done? s p)) [:p1 :p2])) (= 2 (:counter s))))

(invariant inv {system (fn [s] (and (counted s) (holder s)))})
(invariant correctness {system (fn [s] (correct s))} :by [inv])
