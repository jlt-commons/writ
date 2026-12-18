(ns writ.spec-demo.quint-erc20-spec
  "quint's examples/solidity/ERC20/erc20.qnt, module erc20Tests: step draws a sender and
  an amount from 0 to 100, then transfers, approves or transfers from.  totalSupplyInv,
  zeroAddressInv and noOverflowsInv hold over every state of their type, by induction."
  (:require [writ.spec :refer [spec graph on invariant ann refine]]
            [writ.spec-demo.quint-erc20 :as e]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-erc20
  "An ERC20 token."
  {:in {:sender (Or "alice" "bob" "eve") :supply Supply} :out {}})

(refine Supply [n Nat] (<= n 100))
(refine Addr (Or "0" "alice" "bob" "eve"))
(refine Balances (Closed {"0" Nat "alice" Nat "bob" Nat "eve" Nat}))
;; quint's (Address, Address) -> Uint, by owner then spender
(refine Allowances (Closed {"0" Balances "alice" Balances "bob" Balances "eve" Balances}))

(graph
  init  {:ready erc20}
  erc20 {:transfer erc20, :approve erc20, :transfer-from erc20})

(defn settle-supply
  "s with its total supply the sum of its balances, so the states the induction draws
  are those the invariants speak of."
  [s]
  (assoc s :total-supply (reduce + (vals (:balance-of s)))))

;; the states the induction ranges over: their supply adds up (checked of every state an
;; event makes, as each obligation checks its target is of the type)
(refine Erc20State [s {:balance-of Balances :total-supply Nat :allowance Allowances :owner Addr}]
  (= (:total-supply s) (reduce + (vals (:balance-of s))))
  {:build settle-supply})

(ann erc20 [Erc20State -> Any])

(on erc20 {:with {sender e/addrs amount (nd/interval 0 100)}}
  {:transfer      {:with {to e/addrs}
                   :when (fn [s {:keys [sender to amount]}] (= "" (:error (e/transfer s sender to amount))))
                   :by   (fn [s {:keys [sender to amount]}] (:state (e/transfer s sender to amount)))}
   :approve       {:with {spender e/addrs}
                   :when (fn [s {:keys [sender spender amount]}] (= "" (:error (e/approve s sender spender amount))))
                   :by   (fn [s {:keys [sender spender amount]}] (:state (e/approve s sender spender amount)))}
   :transfer-from {:with {from e/addrs to e/addrs}
                   :when (fn [s {:keys [sender from to amount]}] (= "" (:error (e/transfer-from s sender from to amount))))
                   :by   (fn [s {:keys [sender from to amount]}] (:state (e/transfer-from s sender from to amount)))}})

(defn uint?
  "isUint."
  [i]
  (and (<= 0 i) (<= i 115792089237316195423570985008687907853269984665640564039457584007913129639935N)))

(defn total-supply-correct?
  "isTotalSupplyCorrect."
  [state]
  (= (reduce + (vals (:balance-of state))) (:total-supply state)))

(defn zero-address-empty?
  "isZeroAddressEmpty."
  [state]
  (= 0 (get-in state [:balance-of e/zero-address])))

(defn no-overflows?
  "isNoOverflows."
  [state]
  (and (uint? (:total-supply state))
       (every? uint? (vals (:balance-of state)))
       (every? #(every? uint? (vals %)) (vals (:allowance state)))))

(invariant total-supply {erc20 (fn [s] (total-supply-correct? s))})

(invariant zero-address {erc20 (fn [s] (zero-address-empty? s))})

;; balances below MAX_UINT: they add up to the total supply, which is
(invariant no-overflows {erc20 (fn [s] (no-overflows? s))} :by [total-supply])
