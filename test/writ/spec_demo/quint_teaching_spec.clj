(ns writ.spec-demo.quint-teaching-spec
  "quint's TeachingConcurrency/teaching.qnt, checked as `quint verify teaching.qnt
  --inductive-invariant IndInv` checks it: IndInv is inductive, and it gives `correctness`,
  some y is 1 once every process has stopped.  TypeOK is the type of the state at system.
  quint's step stutters once no process is alive; that is the event :stutter here."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-teaching :as t]))

(spec writ.spec-demo.quint-teaching
  "Five processes copy each other's x around a ring."
  {:in {:p0 Dom, :p1 Dom, :p2 Dom, :p3 Dom, :p4 Dom} :out {}})

;; domain = 0.to(d), d = 10
(refine Dom [y Int] (<= 0 y 10))
(refine Local (Closed {:x (Or 0 1), :y Dom, :pc (Or :start :middle :end)}))
(refine State (Closed {:p0 Local, :p1 Local, :p2 Local, :p3 Local, :p4 Local}))

(ann init [{:p0 Dom, :p1 Dom, :p2 Dom, :p3 Dom, :p4 Dom} -> Any])

(graph
  init   {:ready system}
  system {:step system, :stutter system})

(ann system [State -> Any])

(on system {:with {i t/processes}}
  {:step {:when (fn [s {:keys [i]}] (t/alive? s i)) :by (fn [s {:keys [i]}] (t/step s i))}})

(on system {:stutter {:when (fn [s] (t/stopped? s)) :by (fn [s] s)}})

(defn correct
  "correctness: every process at End implies some y is 1."
  [s]
  (or (not (every? (fn [i] (= :end (get-in s [i :pc]))) [:p0 :p1 :p2 :p3 :p4]))
      (some (fn [i] (= 1 (get-in s [i :y]))) [:p0 :p1 :p2 :p3 :p4])))

(defn set-x
  "A process past Start has x 1."
  [s]
  (every? (fn [i] (or (= :start (get-in s [i :pc])) (= 1 (get-in s [i :x])))) [:p0 :p1 :p2 :p3 :p4]))

(invariant ind-inv {system (fn [s] (and (correct s) (set-x s)))})
(invariant correctness {system (fn [s] (correct s))} :by [ind-inv])
