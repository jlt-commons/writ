(ns writ.spec-demo.quint-simple-auction
  "quint's examples/solidity/SimpleAuction/SimpleAuction.qnt (Apache-2.0, Copyright 2023
  Informal Systems): Solidity's simple open auction over a model of the EVM.  The state is
  {:auction {:address-of-this :beneficiary :auction-end-time :highest-bidder :highest-bid
  :pending-returns {addr n} :ended} :evm {:block-time :balances {addr n} :error}}, quint's
  auctionState and evmState.")

(def max-uint
  "MAX_UINT = 2^256 - 1."
  115792089237316195423570985008687907853269984665640564039457584007913129639935N)

(def contract-addrs #{"hanSol" "jajaSol" "yodaSol"})

(def addrs (into #{"null" "alice" "bob" "charlie" "eve"} contract-addrs))

(defn- uint? [i] (and (<= 0 i) (<= i max-uint)))

(defn- evm-send
  "evmSend: value moves from one address to another, or the error flag is set."
  [es from to value]
  (let [bs (:balances es)
        from-bal (- (get bs from) value)
        to-bal (+ (get bs to) value)]
    (if (or (not (uint? from-bal)) (not (uint? to-bal)) (:error es))
      (assoc es :error true)
      (assoc es :balances (if (= from to) bs (assoc bs from from-bal to to-bal))))))

(defn- total-supply
  "totalSupply."
  [balances]
  (reduce + (vals balances)))

(defn- init
  "quint's fixInit, which the tests start from: every address holds 21, hanSol's auction
  for eve ends at 12."
  [_]
  [:ready {:evm {:block-time 10 :balances (zipmap addrs (repeat 21)) :error false}
           :auction {:address-of-this "hanSol" :beneficiary "eve" :highest-bid 0
                     :highest-bidder "null" :auction-end-time 12
                     :pending-returns (zipmap addrs (repeat 0)) :ended false}}])

(defn- bid-result [{:keys [auction evm]} sender value]
  (let [new-return (+ (get-in auction [:pending-returns (:highest-bidder auction)]) (:highest-bid auction))]
    {:new-return new-return
     :auction (assoc auction :highest-bid value :highest-bidder sender
                     :pending-returns (assoc (:pending-returns auction) (:highest-bidder auction) new-return))
     :evm (evm-send evm sender (:address-of-this auction) value)}))

(defn can-bid?
  "bid's guards."
  [s sender value]
  (let [{:keys [auction evm]} s
        r (bid-result s sender value)]
    (and (not (> (:block-time evm) (:auction-end-time auction)))
         (not (<= value (:highest-bid auction)))
         (or (= 0 (:highest-bid auction)) (<= (:new-return r) max-uint))
         (not (:error (:evm r))))))

(defn bid
  "bid."
  [s sender value]
  (select-keys (bid-result s sender value) [:auction :evm]))

(defn- pending [s sender] (get-in s [:auction :pending-returns sender]))

(defn can-withdraw?
  "withdraw's guards where the sender has nothing pending (it stutters) or is no
  contract (the send must not fail)."
  [s sender]
  (or (not (> (pending s sender) 0))
      (and (not (contains? contract-addrs sender))
           (not (:error (evm-send (:evm s) (get-in s [:auction :address-of-this]) sender (pending s sender)))))))

(defn withdraw
  "withdraw by a sender that is no contract: the pending return is sent back."
  [s sender]
  (let [amount (pending s sender)]
    (if (> amount 0)
      {:evm (evm-send (:evm s) (get-in s [:auction :address-of-this]) sender amount)
       :auction (assoc-in (:auction s) [:pending-returns sender] 0)}
      s)))

(defn can-contract-withdraw?
  "withdraw by a contract, which may call back into anything: the balances become any
  others of the same total that leave this contract no poorer."
  [s sender balances]
  (let [this (get-in s [:auction :address-of-this])]
    (and (> (pending s sender) 0) (contains? contract-addrs sender)
         (= (total-supply balances) (total-supply (get-in s [:evm :balances])))
         (>= (get balances this) (get-in s [:evm :balances this])))))

(defn contract-withdraw [s balances] (assoc-in s [:evm :balances] balances))

(defn can-end?
  "auctionEnd's guards."
  [s]
  (and (not (< (get-in s [:evm :block-time]) (get-in s [:auction :auction-end-time])))
       (not (get-in s [:auction :ended]))))

(defn auction-end
  "auctionEnd: the highest bid goes to the beneficiary."
  [s]
  (let [{:keys [auction evm]} s]
    {:auction (assoc auction :ended true)
     :evm (evm-send evm (:address-of-this auction) (:beneficiary auction) (:highest-bid auction))}))

(defn next-block
  "nextBlock."
  [s next-time]
  (assoc-in s [:evm :block-time] next-time))
