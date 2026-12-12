(ns writ.spec-demo.quint-lock-mc-spec
  "Quint's lockMutexOnly (quint/testFixture/veil/lock.qnt, Apache-2.0, Copyright 2022
  Informal Systems) model checked: `mutex` is true of every run but not inductive (Quint's
  lock_induction.out), so #104's induction cannot prove it.  The reachable states of the
  scripts below are an inductive strengthening, so the certificate holds of them."
  (:require [writ.spec :refer [spec graph vars invariant ann refine model-check]]))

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

;; two processes contend for the lock: b waits while a holds it, then enters
(model-check {:inputs [{:moves [[:request :a] [:request :b] [:enter :a] [:enter :b] [:leave :a] [:enter :b]]}
                       {:moves [[:request :b] [:enter :b] [:request :a] [:enter :a] [:leave :b] [:enter :a]]}]})
