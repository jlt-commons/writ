(ns writ.spec-demo.quint-denom-trace-spec
  "quint's examples/cosmos/ics20/denomTrace.qnt, module properChannelsTests: the topology
  is drawn from those whose channel names are unique per chain (216 of them, a row at a
  time), then the
  six transfers of transferSequence run.  simulationTest's assertion, that the trace is
  empty again after them, holds in every reachable state."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.quint-denom-trace :as d]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-denom-trace
  "A token's denomination trace over three chains."
  {:in {} :out {:done Any}})

(def channel-names #{"channelToA" "channelToB" "channelToC"})

(defn channel-names-unique-per-chain?
  "channelNamesUniquePerChain: from each chain, the channels to the others, and to itself,
  differ."
  [topology]
  (let [names (set (keys topology))]
    (and (every? #(= names (set (keys (get topology %)))) names)
         (every? (fn [[from to]]
                   (or (= from to)
                       (every? #(or (= % to) (not= (get-in topology [from to]) (get-in topology [from %]))) names)))
                 (for [a names, b names] [a b])))))

(def proper-rows
  "A chain's channels in a topology channelNamesUniquePerChain keeps: all three differ.
  The topologies it keeps are those whose every row is one of these (the test checks it),
  so they are drawn a row at a time, 6 values each rather than 216 at once."
  (set (filter #(= 3 (count (set (vals %)))) (nd/items (nd/maps-of d/chains channel-names)))))

(graph
  init {:ready sim}
  sim  {:start sim, :step sim, :finish :done})

(on sim
  {:start {:with {a proper-rows b proper-rows c proper-rows}
           :when (fn [s _] (empty? s))
           :by   (fn [_ {:keys [a b c]}] (d/start {"A" a "B" b "C" c}))}
   :step  {:when (fn [s] (and (seq s) (< (:counter s) 6)))
           :by   (fn [s] (d/step s))}
   ;; simulationTest stops after the six transfers
   :finish {:when (fn [s] (and (seq s) (= 6 (:counter s))))}})

(invariant back-home {sim (fn [s] (or (empty? s) (< (:counter s) 6) (= [] (get-in s [:trace :path]))))})

(model-check {})
