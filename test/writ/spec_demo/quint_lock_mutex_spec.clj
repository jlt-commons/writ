(ns writ.spec-demo.quint-lock-mutex-spec
  "Quint's lockMutexOnly: the lock's `mutex` on its own, true of every run
  but not inductive.  As Quint's lock_induction.out has it, the first
  state and every transition keep it but enter's, from a state with one
  process critical and the lock free."
  (:require [writ.spec :refer [spec graph vars invariant ann refine]]))

(spec writ.spec-demo.quint-lock
  {:in    {:moves (Vec (Tuple (Or :request :enter :leave) (Or :a :b :c)))}
   :out   {:done Any}
   :entry steps})

(refine Proc (Or :a :b :c))
(refine Stage {:at (Or :idle :waiting :critical), :visits Int})
(refine Move {:p Proc, :moves (Vec (Tuple (Or :request :enter :leave) Proc))})

(graph
  pick    {:request request, :enter enter, :leave leave, :stop :done}
  request {:ok pick, :blocked pick}
  enter   {:ok pick, :blocked pick}
  leave   {:ok pick, :blocked pick})

(ann request [Move -> Any])
(ann enter [Move -> Any])
(ann leave [Move -> Any])

(vars {stage {:a Stage, :b Stage, :c Stage}, lock (Or :free (Tuple :held Proc)), entries Int})

(defn mutex [v] (<= (count (filter #(= :critical (:at %)) (vals (:stage v)))) 1))

(invariant mutex (fn [s v] (mutex v)))
