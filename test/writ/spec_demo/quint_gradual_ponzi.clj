(ns writ.spec-demo.quint-gradual-ponzi
  "quint's examples/solidity/GradualPonzi/gradualPonzi.qnt (Apache-2.0, Copyright 2023
  Informal Systems; Igor Konnov), module gradualPonziTest: four users and the contract.
  The state is {:evm {:balances {addr n}} :ponzi {:contract addr :investors [addr ..]
  :rewards {addr n}}}, quint's evmState and ponziState.")

(def minimum-investment
  "MINIMUM_INVESTMENT = 10^15."
  1000000000000000)

(def user-addrs #{"alice" "bob" "charlie" "eve"})

(def addrs (conj user-addrs "contract"))

(defn- new-ponzi
  "newPonzi."
  [sender contract]
  {:contract contract :investors [sender] :rewards (zipmap addrs (repeat 0))})

(defn- start
  "quint's `init`: every user has 100 MINIMUM_INVESTMENT, the contract none; alice's
  contract."
  []
  {:evm {:balances (into {} (for [a addrs] [a (if (contains? user-addrs a) (* 100 minimum-investment) 0)]))}
   :ponzi (new-ponzi "alice" "contract")})

(defn- init [_] [:ready (start)])

(defn- receive
  "receive: {:error :evm :ponzi}; error is \"\" when the investment is taken, each
  investor so far, once per time they invested, rewarded an equal cut."
  [evm ponzi investor amount]
  (cond (> amount (get-in evm [:balances investor]))
        {:error "Insufficient funds" :evm evm :ponzi ponzi}
        (< amount minimum-investment)
        {:error "Investment below minimum" :evm evm :ponzi ponzi}
        :else
        (let [cut (quot amount (count (:investors ponzi)))]
          {:evm {:balances (-> (:balances evm)
                               (update investor - amount)
                               (update (:contract ponzi) + amount))}
           :ponzi (assoc ponzi
                         :investors (conj (:investors ponzi) investor)
                         :rewards (reduce (fn [r a] (update r a + cut)) (:rewards ponzi) (:investors ponzi)))
           :error ""})))

(defn can-receive?
  "onReceive's guard: receive gives no error."
  [s investor amount]
  (= "" (:error (receive (:evm s) (:ponzi s) investor amount))))

(defn on-receive
  "onReceive."
  [s investor amount]
  (let [{:keys [evm ponzi]} (receive (:evm s) (:ponzi s) investor amount)]
    {:evm evm :ponzi ponzi}))

(defn on-withdraw
  "onWithdraw: withdraw never errs; the sender is paid their rewards from the contract."
  [s sender]
  (let [reward (get-in s [:ponzi :rewards sender])
        contract (get-in s [:ponzi :contract])]
    {:evm {:balances (-> (get-in s [:evm :balances]) (update sender + reward) (update contract - reward))}
     :ponzi (assoc-in (:ponzi s) [:rewards sender] 0)}))
