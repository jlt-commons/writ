(ns writ.spec-demo.quint-lock-spec
  "Quint's lock, lock.qnt's `safe`: at most one process in its critical
  section, the lock held by the one that is, the stage of every process,
  and at least one entry per process that has visited.  Inductive."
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
(defn holder [v] (every? (fn [p] (= (= :critical (get-in (:stage v) [p :at])) (= [:held p] (:lock v)))) [:a :b :c]))
(defn stage-keys [v] (= #{:a :b :c} (set (keys (:stage v)))))
(defn entered [v] (>= (:entries v) (count (filter #(pos? (:visits %)) (vals (:stage v))))))

(invariant safe (fn [s v] (and (stage-keys v) (mutex v) (holder v) (entered v))))
