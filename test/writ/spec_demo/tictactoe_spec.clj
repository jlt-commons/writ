(ns writ.spec-demo.tictactoe-spec
  "quint's tictactoe.qnt as a behaviour spec: the one wait step `game`,
  X's and O's moves its events, each drawing the square from a set that
  depends on the board (quint's `nondet coordinate = ....oneOf()`), and
  the stutter once the game is over.  quint's `inv`, OHasNotWon: O, playing any empty square, never wins against X's
  strategy.  The simulator finds no violation in 100 samples of 10 steps (tictactoe_ok)."
  (:require [writ.spec :refer [spec graph on always]]
            [writ.spec-demo.tictactoe :as ttt]))

(spec writ.spec-demo.tictactoe
  "Two players take turns on a three by three board."
  {:in  {:board {[1 1] :empty, [1 2] :empty, [1 3] :empty, [2 1] :empty, [2 2] :empty, [2 3] :empty, [3 1] :empty, [3 2] :empty, [3 3] :empty}, :next :x}
   :out {}})

(graph
  game {:move-x game, :move-o game, :over game})

(on game
  {:move-x {:with {square (fn [s] (ttt/x-moves s))}
             :when (fn [s] (and (= :x (:next s)) (not (ttt/game-over? s))))
             :by   (fn [s {:keys [square]}] (ttt/move s :x square))}
   :move-o {:with {square (fn [s] (ttt/empty-squares s))}
             :when (fn [s] (and (= :o (:next s)) (not (ttt/game-over? s))))
             :by   (fn [s {:keys [square]}] (ttt/move s :o square))}
   ;; once the game is over, nothing changes
   :over   {:when (fn [s] (ttt/game-over? s))}})

(always (fn [s] (not (ttt/won? s :o))))
