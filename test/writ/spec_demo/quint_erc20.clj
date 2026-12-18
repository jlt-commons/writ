(ns writ.spec-demo.quint-erc20
  "quint's examples/solidity/ERC20/erc20.qnt (Apache-2.0, Copyright 2023 Informal Systems;
  Igor Konnov), module erc20 with four addresses, \"0\" the zero address.  A state is
  {:balance-of {addr n} :total-supply n :allowance {owner {spender n}} :owner addr}; a
  method returns {:returned-true :error :state}, error \"\" when it succeeds.")

(def zero-address "0")

(def max-uint
  "MAX_UINT = 2^256 - 1."
  115792089237316195423570985008687907853269984665640564039457584007913129639935N)

(def addrs #{"0" "alice" "bob" "eve"})

(defn- new-erc20
  "newErc20."
  [sender initial-supply]
  {:balance-of (into {} (for [a addrs] [a (if (= a sender) initial-supply 0)]))
   :total-supply initial-supply
   :allowance (into {} (for [a addrs] [a (zipmap addrs (repeat 0))]))
   :owner sender})

(defn- init
  "erc20Tests' `init`: the sender and the initial supply drawn (the input)."
  [{:keys [sender supply]}]
  [:ready (new-erc20 sender supply)])

(defn- return-error [msg state] {:error msg :state state :returned-true false})

(defn- return-state [state returned-true] {:error "" :state state :returned-true returned-true})

(defn- first-error
  "require/andRequire: the message of the first condition that fails, else \"\"."
  [& cond-msgs]
  (or (some (fn [[c msg]] (when-not c msg)) (partition 2 cond-msgs)) ""))

(defn- transfer*
  "_transfer."
  [state from to amount]
  (let [from-balance (get-in state [:balance-of from])
        err (first-error (not= from zero-address) "ERC20: transfer from the zero address"
                         (not= to zero-address) "ERC20: transfer to the zero address"
                         (>= from-balance amount) "ERC20: transfer amount exceeds balance")]
    (if (not= err "")
      (return-error err state)
      (return-state (if (= from to)
                      state
                      (-> state
                          (assoc-in [:balance-of from] (- from-balance amount))
                          (update-in [:balance-of to] + amount)))
                    true))))

(defn transfer
  "transfer."
  [state sender to amount]
  (transfer* state sender to amount))

(defn approve
  "approve."
  [state sender spender amount]
  (let [err (first-error (not= sender zero-address) "ERC20: transfer from the zero address"
                         (not= spender zero-address) "ERC20: transfer to the zero address")]
    (if (not= err "")
      (return-error err state)
      (return-state (assoc-in state [:allowance sender spender] amount) true))))

(defn transfer-from
  "transferFrom."
  [state sender from to amount]
  (let [current (get-in state [:allowance from sender])
        err (first-error (>= current amount) "ERC20: insufficient allowance"
                         (not= from zero-address) "ERC20: approve from the zero address"
                         (not= to zero-address) "ERC20: approve to the zero address")
        updated (if (= current max-uint) state (update-in state [:allowance from sender] - amount))]
    (if (not= err "")
      (return-error err state)
      (transfer* updated from to amount))))
