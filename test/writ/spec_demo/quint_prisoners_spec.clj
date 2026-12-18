(ns writ.spec-demo.quint-prisoners-spec
  "quint's examples/puzzles/prisoners/prisoners.qnt, instance prisoners3, under its
  `fairness`: weak fairness of counterStep and of nonCounterStep(p) for each non-counter.
  quint states the temporal properties but checks none of them.

  countInv and safetyInv hold in every reachable state.  quint's `done` is count == 5
  (2 * allPrisoners.size() - 1), where Prisoners.tla's Done is count = 4
  (2 * (Cardinality(Prisoner) - 1)).  Count reaches 5 only when switch A starts up, so
  quint's liveness, eventually(done), is violated even under fairness: a fair lasso
  starting with A down never gets there.  Prisoners.tla's Liveness, <>Done with its Done,
  holds under the fairness and is violated without it."
  (:require [writ.spec :refer [spec graph on invariant fair temporal model-check]]
            [writ.spec-demo.quint-prisoners :as p]))

(spec writ.spec-demo.quint-prisoners
  "Three prisoners and two switches."
  {:in {:a-up Bool :b-up Bool} :out {}})

(graph
  init   {:ready system}
  system {:counter system, :non-counter system})

(on system
  {:counter {:by (fn [s] (p/counter-step s))}})

(on system {:with {pr p/non-counters}}
  {:non-counter {:by (fn [s {:keys [pr]}] (p/non-counter-step s pr))}})

(defn done?
  "quint's `done`: count == 2 * allPrisoners.size() - 1, that is 5."
  [s]
  (= 5 (:count s)))

(defn tla-done?
  "Prisoners.tla's Done: count = 2 * (Cardinality(Prisoner) - 1), that is 4."
  [s]
  (= 4 (:count s)))

(defn safe?
  "safetyInv: done implies every non-counter has switched A up."
  [s]
  (or (not (done? s)) (every? #(pos? (get-in s [:times %])) p/non-counters)))

(defn tla-safe?
  "Prisoners.tla's Safety, over its Done."
  [s]
  (or (not (tla-done? s)) (every? #(pos? (get-in s [:times %])) p/non-counters)))

(defn counted?
  "countInv: count is the total switched, less one if A is up, or one more than that."
  [s]
  (let [total (reduce + (vals (:times s)))
        base (- total (if (:a-up s) 1 0))]
    (contains? #{base (inc base)} (:count s))))

;; quint's fairness; its init is a state, writ's `init` a step, fair so that it runs
(fair :weak init)
(fair :weak :counter)
(fair :weak [system :non-counter {:pr "B"}])
(fair :weak [system :non-counter {:pr "C"}])

(invariant count-inv {system (fn [s] (counted? s))})
(invariant safety-inv {system (fn [s] (safe? s))})
(invariant tla-safety {system (fn [s] (tla-safe? s))})

;; quint's liveness, eventually(done): violated
(temporal liveness (eventually (fn [s] (done? s))))

;; Prisoners.tla's Liveness: holds under the fairness
(temporal tla-liveness (eventually (fn [s] (tla-done? s))))

(model-check {})
