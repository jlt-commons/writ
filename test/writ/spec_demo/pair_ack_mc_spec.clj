(ns writ.spec-demo.pair-ack-mc-spec
  "The pair ack model checked: the acknowledgement arrives at a step of one
  branch while the other computes, in every order (writ-c7d.83), and the
  count is one by the join."
  (:require [writ.spec :refer [spec graph on vars invariant ann temporal model-check]]
            [writ.spec-demo.pair-ack :as t]))

(spec writ.spec-demo.pair-ack
  {:in  {:n (Or 0 1)}
   :out {:done Int}})

(graph
  start                   {:ok (all waiting compute)}
  waiting                 {:ack acked}
  (join acked compute)    {:ok finish}
  finish                  {:ok :done})

(on waiting {:ack {:by (fn [n] (t/ack n))}})

(vars {acks Nat})

(ann waiting [Int -> Any])
(ann acked [Int -> Any])
(ann compute [Int -> Any])
(ann finish [(Tuple Int Int) -> Any])

(invariant once {acked (fn [_ v] (= 1 (:acks v)))
                 finish (fn [_ v] (= 1 (:acks v)))
                 compute (fn [_ v] (<= (:acks v) 1))})

(model-check {})

(temporal finishes (eventually :done)
  :fair [[:weak (or start :ack acked compute finish)]]
  :rank {start (fn [s] 5) waiting (fn [s] 2) acked (fn [s] 1) compute (fn [s] 1) finish (fn [s] 0)})
