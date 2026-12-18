(ns writ.spec-demo.quint-simple-ponzi-spec
  "quint's examples/solidity/SimplePonzi/simplePonzi.qnt, simplePonziTest: step draws the
  investor and an amount from -10 to the investor's balance plus 10.  noNegativeInv holds
  over every state of its type, proved by induction with the last investment never
  negative."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-simple-ponzi :as p]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-simple-ponzi
  "A Ponzi scheme: each investment pays the last investor."
  {:in {} :out {}})

(refine Addr (Or "alice" "bob" "charlie" "eve"))
(refine Balances (Closed {"alice" Int "bob" Int "charlie" Int "eve" Int}))

(graph
  init  {:ready ponzi}
  ponzi {:on-receive ponzi})

(ann ponzi [{:evm {:balances Balances}
             :ponzi {:current-investor Addr :current-investment Int}} -> Any])

;; quint's amount is drawn from (-10).to(balance(investor) + 10): here from -10 to the
;; largest balance plus 10, those past the investor's own plus 10 left out by the guard
(on ponzi
  {:on-receive {:with {investor p/addrs
                       amount (fn [s] (nd/interval -10 (+ 10 (reduce max (vals (get-in s [:evm :balances]))))))}
                :when (fn [s {:keys [investor amount]}]
                        (and (<= amount (+ 10 (get-in s [:evm :balances investor])))
                             (p/can-receive? s investor amount)))
                :by   (fn [s {:keys [investor amount]}] (p/on-receive s investor amount))}})

(invariant investment-not-negative {ponzi (fn [s] (<= 0 (get-in s [:ponzi :current-investment])))})

;; not inductive alone: a negative last investment lets a negative one in
(invariant no-negative {ponzi (fn [s] (every? #(<= 0 %) (vals (get-in s [:evm :balances]))))}
  :by [investment-not-negative])
