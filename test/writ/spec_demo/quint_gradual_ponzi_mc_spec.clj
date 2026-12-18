(ns writ.spec-demo.quint-gradual-ponzi-mc-spec
  "quint's examples/solidity/GradualPonzi/gradualPonzi.qnt with the amounts at their
  corners: -10, -1, 0, MINIMUM_INVESTMENT and one less, and every balance and one more.
  Model checked within 3 steps: noBrokeInv is violated, bob investing all he has (the
  .qnt's brokeTest), and noNegativeInv holds in every state seen.  The observation
  leftovers, rewards that do not add up to the contract's balance, is reached on the third
  investment, cut in three."
  (:require [writ.spec :refer [spec graph on invariant ann refine model-check]]
            [writ.spec-demo.quint-gradual-ponzi :as p]))

(spec writ.spec-demo.quint-gradual-ponzi
  "A Ponzi scheme: each investment is shared out among the investors before it."
  {:in {} :out {}})

(refine Addr (Or "alice" "bob" "charlie" "eve" "contract"))
(refine Amounts (Closed {"alice" Int "bob" Int "charlie" Int "eve" Int "contract" Int}))

(graph
  init  {:ready ponzi}
  ponzi {:on-receive ponzi, :on-withdraw ponzi})

(ann ponzi [{:evm {:balances Amounts}
             :ponzi {:contract "contract" :investors (Vec Addr) :rewards Amounts}} -> Any])

(defn corner-amounts
  "The amounts the search draws: those at the bounds receive tests."
  [s]
  (into (hash-set -10 -1 0 p/minimum-investment (dec p/minimum-investment))
        (mapcat (fn [b] [b (inc b)]))
        (vals (get-in s [:evm :balances]))))

(on ponzi {:with {investor p/user-addrs}}
  {:on-receive  {:with {amount (fn [s] (corner-amounts s))}
                 :when (fn [s {:keys [investor amount]}]
                         (and (<= amount (+ 10 (get-in s [:evm :balances investor])))
                              (p/can-receive? s investor amount)))
                 :by   (fn [s {:keys [investor amount]}] (p/on-receive s investor amount))}
   :on-withdraw {:by (fn [s {:keys [investor]}] (p/on-withdraw s investor))}})

(invariant no-negative {ponzi (fn [s] (every? #(<= 0 %) (vals (get-in s [:evm :balances]))))})

(invariant no-broke {ponzi (fn [s] (every? #(pos? (+ (get-in s [:evm :balances %]) (get-in s [:ponzi :rewards %])))
                                           p/user-addrs))})

(defn leftovers?
  "the observation leftovers: the rewards do not add up to the contract's balance."
  [s]
  (not= (reduce + (vals (get-in s [:ponzi :rewards]))) (get-in s [:evm :balances "contract"])))

(model-check {:max-steps 3})
