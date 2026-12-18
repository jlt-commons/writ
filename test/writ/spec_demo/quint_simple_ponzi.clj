(ns writ.spec-demo.quint-simple-ponzi
  "quint's examples/solidity/SimplePonzi/simplePonzi.qnt (Apache-2.0, Copyright 2023
  Informal Systems; Igor Konnov), module simplePonziTest: four addresses, alice's contract.
  The state is {:evm {:balances {addr n}} :ponzi {:current-investor addr
  :current-investment n}}, quint's evmState and ponziState.")

(def addrs #{"alice" "bob" "charlie" "eve"})

(defn- new-ponzi
  "newPonzi."
  [owner]
  {:current-investor owner :current-investment 0})

(defn- start
  "quint's `init`: every account has 10000 tokens, alice's contract."
  []
  {:evm {:balances {"alice" 10000 "bob" 10000 "charlie" 10000 "eve" 10000}}
   :ponzi (new-ponzi "alice")})

(defn- init [_] [:ready (start)])

(defn- receive
  "receive: {:error :evm :ponzi}; error is \"\" when the investment is taken."
  [evm ponzi investor amount]
  (cond (> amount (get-in evm [:balances investor]))
        {:error "Insufficient funds" :evm evm :ponzi ponzi}
        (< amount (quot (* 11 (:current-investment ponzi)) 10))
        {:error "New investment must be 110% of the last one" :evm evm :ponzi ponzi}
        :else
        {:evm {:balances (-> (:balances evm)
                             (update investor - amount)
                             (update (:current-investor ponzi) + amount))}
         :ponzi {:current-investor investor :current-investment amount}
         :error ""}))

(defn can-receive?
  "onReceive's guard: receive gives no error."
  [s investor amount]
  (= "" (:error (receive (:evm s) (:ponzi s) investor amount))))

(defn on-receive
  "onReceive."
  [s investor amount]
  (let [{:keys [evm ponzi]} (receive (:evm s) (:ponzi s) investor amount)]
    {:evm evm :ponzi ponzi}))
