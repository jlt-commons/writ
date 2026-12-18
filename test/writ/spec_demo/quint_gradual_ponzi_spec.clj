(ns writ.spec-demo.quint-gradual-ponzi-spec
  "quint's examples/solidity/GradualPonzi/gradualPonzi.qnt, gradualPonziTest: step draws
  a user, then receives an amount from -10 to their balance plus 10, or withdraws their
  rewards.  noNegativeInv holds over every state of its type, by induction, with what
  the contract holds covering the rewards it owes.  The type's balances are Nat, so each
  obligation also shows no balance goes negative."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-gradual-ponzi :as p]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-gradual-ponzi
  "A Ponzi scheme: each investment is shared out among the investors before it."
  {:in {} :out {}})

(refine Addr (Or "alice" "bob" "charlie" "eve" "contract"))
(refine Amounts (Closed {"alice" Nat "bob" Nat "charlie" Nat "eve" Nat "contract" Nat}))

(graph
  init  {:ready ponzi}
  ponzi {:on-receive ponzi, :on-withdraw ponzi})

(ann ponzi [{:evm {:balances Amounts}
             :ponzi {:contract "contract" :investors (Vec Addr) :rewards Amounts}} -> Any])

(on ponzi {:with {investor p/user-addrs}}
  {:on-receive  {:with {amount (fn [s] (nd/interval -10 (+ 10 (reduce max (vals (get-in s [:evm :balances]))))))}
                 :when (fn [s {:keys [investor amount]}]
                         (and (<= amount (+ 10 (get-in s [:evm :balances investor])))
                              (p/can-receive? s investor amount)))
                 :by   (fn [s {:keys [investor amount]}] (p/on-receive s investor amount))}
   :on-withdraw {:by (fn [s {:keys [investor]}] (p/on-withdraw s investor))}})

(defn owed [s] (reduce + (vals (get-in s [:ponzi :rewards]))))

;; the strengthening: the contract's balance covers the rewards it owes, since each
;; investment is cut into as many shares as there are investors, rounded down
(invariant solvent {ponzi (fn [s] (and (pos? (count (get-in s [:ponzi :investors])))
                                       (every? #(<= 0 %) (vals (get-in s [:ponzi :rewards])))
                                       (<= (owed s) (get-in s [:evm :balances "contract"]))))})

(invariant no-negative {ponzi (fn [s] (every? #(<= 0 %) (vals (get-in s [:evm :balances]))))}
  :by [solvent])
