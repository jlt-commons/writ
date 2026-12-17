(ns writ.spec-demo.quint-teaching
  "quint's examples/classic/distributed/TeachingConcurrency/teaching.qnt (Apache-2.0,
  Copyright 2022 Informal Systems), after Lamport's Teaching Concurrency: five processes,
  each sets x to 1, then copies the x of the next one around the ring into its y, and
  stops.  The state is {p {:x n :y n :pc pc}} for the processes :p0 to :p4; y starts at a
  value drawn from 0 to 10.")

(def processes #{:p0 :p1 :p2 :p3 :p4})

;; (i + 1) % n
(def next-of {:p0 :p1, :p1 :p2, :p2 :p3, :p3 :p4, :p4 :p0})

(defn- init
  "quint's `init`, the initial ys given: x 0 and pc Start for each."
  [ys]
  [:ready {:p0 {:x 0 :y (:p0 ys) :pc :start} :p1 {:x 0 :y (:p1 ys) :pc :start}
           :p2 {:x 0 :y (:p2 ys) :pc :start} :p3 {:x 0 :y (:p3 ys) :pc :start}
           :p4 {:x 0 :y (:p4 ys) :pc :start}}])

(defn- main
  "quint's `main`: one step of a process s, prev the next one's local state."
  [s prev]
  (case (:pc s)
    :start (assoc s :x 1 :pc :middle)
    :middle (assoc s :y (:x prev) :pc :end)
    :end s))

(defn alive? [state i] (not= :end (get-in state [i :pc])))

(defn step [state i] (assoc state i (main (get state i) (get state (get next-of i)))))

(defn stopped? [state] (not-any? (fn [i] (alive? state i)) [:p0 :p1 :p2 :p3 :p4]))
