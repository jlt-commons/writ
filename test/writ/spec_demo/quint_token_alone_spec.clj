(ns writ.spec-demo.quint-token-alone-spec
  "Quint's token: neverStopped on its own, true of every run, not
  inductive: from a state with no holder, finish stops it."
  (:require [writ.spec :refer [spec graph vars invariant ann refine]]))

(spec writ.spec-demo.quint-token
  {:in    {:moves (Vec (Tuple (Or :pass :finish) (Or :a :b) (Or :a :b)))}
   :out   {:done Any}
   :entry steps})

(refine Node (Or :a :b))
(refine Move {:n Node, :m Node, :moves (Vec (Tuple (Or :pass :finish) Node Node))})

(graph
  pick   {:pass pass, :finish finish, :stop :done}
  pass   {:ok pick, :blocked pick}
  finish {:ok pick, :blocked pick})

(ann pass [Move -> Any])
(ann finish [Move -> Any])

(vars {holders (Set Node), stopped Bool})

(invariant never-stopped (fn [s v] (not (:stopped v))))
