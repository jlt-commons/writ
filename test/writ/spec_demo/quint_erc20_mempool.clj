(ns writ.spec-demo.quint-erc20-mempool
  "quint's examples/solidity/ERC20/erc20.qnt, module mempool: users submit transactions to
  a mempool, which commits them in any order.  The state is {:erc20 state :mempool #{tx}
  :last-tx tx}, a tx {:kind :status :sender :spender :from-addr :to-addr :amount}."
  (:require [writ.spec-demo.quint-erc20 :as e]))

(def none-tx
  "NoneTx."
  {:kind "none" :status "none" :sender e/zero-address :spender e/zero-address
   :from-addr e/zero-address :to-addr e/zero-address :amount 0})

(defn transfer-tx [sender to amount]
  (assoc none-tx :kind "transfer" :status "pending" :sender sender :to-addr to :amount amount))

(defn approve-tx [sender spender amount]
  (assoc none-tx :kind "approve" :status "pending" :sender sender :spender spender :amount amount))

(defn transfer-from-tx [sender from to amount]
  (assoc none-tx :kind "transferFrom" :status "pending" :sender sender :from-addr from :to-addr to :amount amount))

(defn- init
  "mempool's `init`: the sender and the initial supply drawn (the input)."
  [{:keys [sender supply]}]
  [:ready {:erc20 (#'e/new-erc20 sender supply) :mempool #{} :last-tx none-tx}])

(defn submit
  "submit: tx joins the mempool."
  [s tx]
  (assoc s :mempool (conj (:mempool s) tx) :last-tx tx))

(defn- apply-tx [erc20 tx]
  (case (:kind tx)
    "transfer" (e/transfer erc20 (:sender tx) (:to-addr tx) (:amount tx))
    "approve" (e/approve erc20 (:sender tx) (:spender tx) (:amount tx))
    "transferFrom" (e/transfer-from erc20 (:sender tx) (:from-addr tx) (:to-addr tx) (:amount tx))))

(defn commit
  "commit: tx leaves the mempool and runs; last-tx keeps its status, the error or
  \"success\"."
  [s tx]
  (let [r (apply-tx (:erc20 s) tx)]
    {:erc20 (:state r)
     :mempool (disj (:mempool s) tx)
     :last-tx (assoc tx :status (if (not= "" (:error r)) (:error r) "success"))}))
