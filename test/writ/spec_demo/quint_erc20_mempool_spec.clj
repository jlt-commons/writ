(ns writ.spec-demo.quint-erc20-mempool-spec
  "quint's examples/solidity/ERC20/erc20.qnt, module mempool: step submits a transfer, an
  approve or a transferFrom, the amount drawn from 0 to MAX_UINT, or commits one from the
  mempool.  transferFromWhileApproveInFlightTest, run by writ.run, reaches the
  observation transferFromWhileApproveInFlight: bob spends the old allowance while the
  approve that lowers it waits."
  (:require [writ.spec :refer [spec graph on]]
            [writ.spec-demo.quint-erc20 :as e]
            [writ.spec-demo.quint-erc20-mempool :as m]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-erc20-mempool
  "An ERC20 token behind a mempool."
  {:in {:sender (Or "alice" "bob" "eve") :supply Nat} :out {}})

(graph
  init    {:ready mempool}
  mempool {:submit-transfer mempool, :submit-approve mempool, :submit-transfer-from mempool, :commit mempool})

(on mempool
  {:submit-transfer      {:with {sender e/addrs amount (nd/interval 0 e/max-uint) to e/addrs}
                          :by   (fn [s {:keys [sender to amount]}] (m/submit s (m/transfer-tx sender to amount)))}
   :submit-approve       {:with {sender e/addrs amount (nd/interval 0 e/max-uint) spender e/addrs}
                          :by   (fn [s {:keys [sender spender amount]}] (m/submit s (m/approve-tx sender spender amount)))}
   :submit-transfer-from {:with {sender e/addrs amount (nd/interval 0 e/max-uint) from e/addrs to e/addrs}
                          :by   (fn [s {:keys [sender from to amount]}]
                                  (m/submit s (m/transfer-from-tx sender from to amount)))}
   :commit               {:with {tx (fn [s] (:mempool s))}
                          :by   (fn [s {:keys [tx]}] (m/commit s tx))}})

(defn transfer-from-while-approve-in-flight?
  "the observation transferFromWhileApproveInFlight."
  [s]
  (let [last-tx (:last-tx s)]
    (and (= "transferFrom" (:kind last-tx)) (> (:amount last-tx) 0) (= "success" (:status last-tx))
         (boolean (some (fn [tx] (and (= "approve" (:kind tx)) (= (:sender tx) (:from-addr last-tx))
                                      (= (:spender tx) (:sender last-tx))
                                      (< (:amount tx) (:amount last-tx)) (> (:amount tx) 0)))
                        (:mempool s))))))
