(ns writ.spec-demo.quint-secret-santa-redraw-spec
  "quint's secret_santa.qnt with step_with_redraw: after a bad draw the drawer draws again
  before putting their paper back, and Gabriela memorizes who had drawn by then.
  everyone_gets_a_santa and `inv` hold, but safe_from_memorizers is violated: Gabriela can
  work out someone's Santa.  When the last paper is the drawer's own, no step is enabled."
  (:require [clojure.set :as set]
            [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-secret-santa :as ss]))

(spec writ.spec-demo.quint-secret-santa
  "Five people draw names from a bowl, and draw again when they get themselves."
  {:in {} :out {}})

;; the other step variants' fns
(ann redraw [{:recipient (Map String String) :bowl (Set String) :last-draw Any :memory (Map String (Set String))} String String -> Any])
(ann restart [Any -> Any])

(graph
  init  {:ready draws}
  draws {:draw draws, :stutter draws, :redraw draws})

(on draws
  {:draw    {:with {santa (fn [s] (ss/waiting s)) recipient (fn [s] (:bowl s))}
             :when (fn [s _] (and (= :ok (:last-draw s)) (seq (:bowl s))))
             :by   (fn [s {:keys [santa recipient]}] (ss/draw-recipient s santa recipient))}
   :stutter {:when (fn [s] (and (= :ok (:last-draw s)) (empty? (:bowl s))))}
   :redraw  {:with {fresh (fn [s] (:bowl s))}
             :when (fn [s {:keys [fresh]}] (and (vector? (:last-draw s)) (seq (:bowl s))
                                                (not= fresh (second (:last-draw s)))))
             :by   (fn [s {:keys [fresh]}] (ss/redraw s (second (:last-draw s)) fresh))}})

(defn no-self-santa? [s] (every? (fn [[santa r]] (not= santa r)) (:recipient s)))

(defn finds-out-a-santa?
  "gabriela_finds_out_a_santa: for someone she memorized, one participant is left who can
  be their Santa."
  [s]
  (boolean (some (fn [p] (when-let [m (get-in s [:memory p])]
                           (= 1 (count (set/difference ss/participants m)))))
                 ss/participants)))

(invariant everyone-gets-a-santa
  {draws (fn [s] (or (seq (:bowl s)) (= ss/participants (set (vals (:recipient s))))))})

(invariant inv {draws (fn [s] (or (not= :ok (:last-draw s)) (no-self-santa? s)))})

(invariant safe-from-memorizers {draws (fn [s] (not (finds-out-a-santa? s)))})

(model-check {})
