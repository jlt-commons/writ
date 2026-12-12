(ns writ.spec-demo.quint-semaphore-spec
  "Quint's semaphore_proofs.lean and semaphore_split_proofs.lean: mutex and
  freeWhenEmpty, each proved over the two of them, as holds_by_invariants
  proves them.  Accepted."
  (:require [writ.spec :refer [spec graph vars invariant ann refine]]))

(spec writ.spec-demo.quint-semaphore
  {:in    {:moves (Vec (Tuple (Or :enter :leave) (Or :a :b :c)))}
   :out   {:done Any}
   :entry steps})

(refine Proc (Or :a :b :c))
(refine Move {:p Proc, :moves (Vec (Tuple (Or :enter :leave) Proc))})

(graph
  pick  {:enter enter, :leave leave, :stop :done}
  enter {:ok pick, :blocked pick}
  leave {:ok pick, :blocked pick})

(ann enter [Move -> Any])
(ann leave [Move -> Any])

(vars {critical (Set Proc), free Bool})

;; at most one process is in its critical section
(defn mutex [v] (<= (count (:critical v)) 1))
;; no process is in while the lock is free
(defn free-when-empty [v] (or (empty? (:critical v)) (not (:free v))))

(invariant mutex (fn [s v] (mutex v)) :by [free-when-empty])
(invariant free-when-empty (fn [s v] (free-when-empty v)) :by [mutex])
