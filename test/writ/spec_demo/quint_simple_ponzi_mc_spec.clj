(ns writ.spec-demo.quint-simple-ponzi-mc-spec
  "quint's examples/solidity/SimplePonzi/simplePonzi.qnt with the amounts at their corners:
  -10, -1, 0, 110% of the last investment and one less, and every balance and one more.
  So drawn, the reachable states are 45, and noNegativeInv holds in each.  The observation
  noProgress is reached in one step, alice investing all she has in her own contract, after
  which nothing is enabled: the deadlock is the end of the game."
  (:require [writ.spec :refer [spec graph on invariant ann refine model-check]]
            [writ.spec-demo.quint-simple-ponzi :as p]))

(spec writ.spec-demo.quint-simple-ponzi
  "A Ponzi scheme: each investment pays the last investor."
  {:in {} :out {}})

(refine Addr (Or "alice" "bob" "charlie" "eve"))
(refine Balances (Closed {"alice" Int "bob" Int "charlie" Int "eve" Int}))

(graph
  init  {:ready ponzi}
  ponzi {:on-receive ponzi})

(ann ponzi [{:evm {:balances Balances} :ponzi {:current-investor Addr :current-investment Int}} -> Any])

(defn corner-amounts
  "The amounts the search draws: those at the bounds receive tests."
  [s]
  (let [min-next (quot (* 11 (get-in s [:ponzi :current-investment])) 10)
        bs (vals (get-in s [:evm :balances]))]
    (into (hash-set -10 -1 0 min-next (dec min-next)) (mapcat (fn [b] [b (inc b)])) bs)))

(on ponzi
  {:on-receive {:with {investor p/addrs amount (fn [s] (corner-amounts s))}
                :when (fn [s {:keys [investor amount]}]
                        (and (<= amount (+ 10 (get-in s [:evm :balances investor])))
                             (p/can-receive? s investor amount)))
                :by   (fn [s {:keys [investor amount]}] (p/on-receive s investor amount))}})

(invariant no-negative {ponzi (fn [s] (every? #(<= 0 %) (vals (get-in s [:evm :balances]))))})

(defn no-progress?
  "the observation noProgress: nobody can invest 110% of the last investment, plus one."
  [s]
  (let [amount (inc (quot (* 11 (get-in s [:ponzi :current-investment])) 10))]
    (not-any? #(p/can-receive? s % amount) p/addrs)))

(model-check {})
