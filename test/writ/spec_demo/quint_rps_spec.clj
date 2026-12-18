(ns writ.spec-demo.quint-rps-spec
  "quint's examples/games/rock_paper_scissors/play_rock_paper_scissors.qnt: quint's step is
  one action, an if over the status; here each branch is an event guarded by its
  condition.  winInv holds in every reachable state (quint verify)."
  (:require [writ.spec :refer [spec graph on invariant model-check ann]]
            [writ.spec-demo.quint-rps :as rps]))

(spec writ.spec-demo.quint-rps
  "Two players play rock, paper, scissors."
  {:in {} :out {}})

(ann beats? [Keyword Keyword -> Bool])

(graph
  init {:ready game}
  game {:decide-moves game, :find-winner game, :reset game})

(on game
  {:decide-moves {:with {m1 rps/moves m2 rps/moves}
                  :when (fn [s _] (= :started (:status s)))
                  :by   (fn [s {:keys [m1 m2]}] (rps/decide-moves s m1 m2))}
   :find-winner  {:when (fn [s] (= :pending (:status s)))
                  :by   (fn [s] (rps/find-winner s))}
   :reset        {:when (fn [s] (not (contains? #{:started :pending} (:status s))))
                  :by   (fn [s] (rps/reset s))}})

(defn won-fairly?
  "winInv: a winner's move beats the other's."
  [s]
  (and (or (not= [:winner "Mahtab"] (:status s)) (rps/beats? (:p1 s) (:p2 s)))
       (or (not= [:winner "Gabriela"] (:status s)) (rps/beats? (:p2 s) (:p1 s)))))

(invariant win-inv {game (fn [s] (won-fairly? s))})

(model-check {})
