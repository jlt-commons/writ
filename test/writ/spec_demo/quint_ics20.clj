(ns writ.spec-demo.quint-ics20
  "quint's examples/cosmos/ics20/ics20.qnt (Apache-2.0, Copyright 2023 Informal Systems;
  Gabriela Moreira and Thomas Pani): ICS-20 fungible token transfer over the bank of
  ics20/bank.qnt (writ.spec-demo.quint-ics20-bank) and the denomination traces of
  denomTrace.qnt (writ.spec-demo.quint-denom-trace), and module ics20Test's state machine.

  A chain's state is {:bank accounts :channels {channel counterparty}
  :channel-escrow-addresses {channel address} :out-packets #{packet}
  :received-but-unacknowledged-packets #{packet} :in-acknowledgements #{ack}
  :in-timeouts #{packet}}; a packet {:data {:denom :amount :sender :receiver :memo}
  :source-port :source-channel :dest-port :dest-channel}; an acknowledgement {:success
  :error-message :packet}.  ics20Test's state, chainStates, is {chain chain-state}.  An
  action not enabled returns nil."
  (:require [writ.spec-demo.quint-denom-trace :as dt]
            [writ.spec-demo.quint-ics20-bank :as bank]))

;; bank.qnt's and denomTrace.qnt's defs, as their ports have them
(defn- burn-coins [accounts sender denom amount] (#'bank/burn-coins accounts sender denom amount))
(defn- mint-coins [accounts receiver denom amount] (#'bank/mint-coins accounts receiver denom amount))
(defn- transfer-coins [accounts sender receiver denom amount]
  (#'bank/transfer-coins accounts sender receiver denom amount))
(defn- moving-back? [denom-trace hop] (#'dt/moving-back-along-trace? denom-trace hop))
(defn- update-trace [moving-back denom-trace hop] (#'dt/update-trace moving-back denom-trace hop))

(defn- get-counterparty
  "getCounterparty."
  [chain-state source-channel]
  (get (:channels chain-state) source-channel))

(defn- send-fungible-tokens
  "sendFungibleTokens: burn the sender's vouchers when the token moves back along its
  trace, else escrow them, and on success queue the packet."
  [chain-state denomination amount sender receiver source-port source-channel]
  (let [bank-result (if (moving-back? denomination {:port source-port :channel source-channel})
                      (burn-coins (:bank chain-state) sender denomination amount)
                      (let [escrow (get (:channel-escrow-addresses chain-state) source-channel)]
                        (transfer-coins (:bank chain-state) sender escrow denomination amount)))]
    (if (:success bank-result)
      (let [packet {:data {:denom denomination :amount amount :sender sender :receiver receiver :memo ""}
                    :source-port source-port
                    :source-channel source-channel
                    :dest-port "transfer"
                    :dest-channel (get-counterparty chain-state source-channel)}]
        (assoc chain-state
               :bank (:accounts bank-result)
               :out-packets (conj (:out-packets chain-state) packet)))
      chain-state)))

(defn- on-recv-packet
  "onRecvPacket: unescrow to the receiver when the token moves back along its trace, else
  mint vouchers; [chain-state acknowledgement]."
  [chain-state packet]
  (let [data (:data packet)
        moving-back (moving-back? (:denom data) {:port (:source-port packet) :channel (:source-channel packet)})
        new-denom (update-trace moving-back (:denom data) {:port (:dest-port packet) :channel (:dest-channel packet)})
        [bank-result error-message]
        (if moving-back
          (let [escrow (get (:channel-escrow-addresses chain-state) (:dest-channel packet))]
            [(transfer-coins (:bank chain-state) escrow (:receiver data) new-denom (:amount data))
             "transfer coins failed"])
          [(mint-coins (:bank chain-state) (:receiver data) new-denom (:amount data))
           "mint coins failed"])]
    [(assoc chain-state :bank (:accounts bank-result))
     (if (:success bank-result)
       {:success true :error-message "" :packet packet}
       {:success false :error-message error-message :packet packet})]))

(defn- refund-tokens
  "refundTokens: mint back burnt vouchers, or unescrow escrowed tokens; a bank failure is
  a noop."
  [chain-state packet]
  (let [data (:data packet)
        bank-result (if (moving-back? (:denom data) {:port (:source-port packet) :channel (:source-channel packet)})
                      (mint-coins (:bank chain-state) (:sender data) (:denom data) (:amount data))
                      (let [escrow (get (:channel-escrow-addresses chain-state) (:source-channel packet))]
                        (transfer-coins (:bank chain-state) escrow (:sender data) (:denom data) (:amount data))))]
    (if (:success bank-result)
      (assoc chain-state :bank (:accounts bank-result))
      chain-state)))

(defn- on-acknowledge-packet
  "onAcknowledgePacket."
  [chain-state packet acknowledgement]
  (if (:success acknowledgement) chain-state (refund-tokens chain-state packet)))

(defn- on-timeout-packet
  "onTimeoutPacket."
  [chain-state packet]
  (refund-tokens chain-state packet))

;; --- module ics20Test: the state machine -------------------------------------------------

(def channel-topology
  "CHANNEL_TOPOLOGY."
  {"A" {"B" "channelToB" "C" "channelToC"}
   "B" {"A" "channelToA" "C" "channelToC"}
   "C" {"A" "channelToA" "B" "channelToB"}})

(def chains "CHAINS." (set (keys channel-topology)))

(def channel-counterparties
  "channelCounterparties: per chain, each local channel's counterparty channel."
  (into {} (for [chain chains]
             [chain (into {} (for [other (keys (get channel-topology chain))]
                               [(get-in channel-topology [chain other]) (get-in channel-topology [other chain])]))])))

(defn- has-channel-between?
  "hasChannelBetween."
  [source-chain dest-chain]
  (and (not= source-chain dest-chain)
       (contains? channel-topology source-chain)
       (contains? (get channel-topology source-chain) dest-chain)))

(defn- traveling-between?
  "isTravelingBetween."
  [packet source-chain dest-chain]
  (and (has-channel-between? source-chain dest-chain)
       (contains? (get channel-counterparties source-chain) (:source-channel packet))
       (= (get-in channel-counterparties [source-chain (:source-channel packet)]) (:dest-channel packet))))

(defn send-packet
  "sendPacket."
  [chain-states source-chain dest-chain denom amount sender receiver]
  (when (has-channel-between? source-chain dest-chain)
    (assoc chain-states source-chain
           (send-fungible-tokens (get chain-states source-chain) denom amount sender receiver
                                 "transfer" (get-in channel-topology [source-chain dest-chain])))))

(defn packets-between
  "The packets receivePacket and timeoutPacket draw from: those in flight from source-chain
  to dest-chain."
  [chain-states source-chain dest-chain]
  (set (filter #(traveling-between? % source-chain dest-chain) (:out-packets (get chain-states source-chain)))))

(defn receive-packet
  "receivePacket, of the drawn packet."
  [chain-states source-chain dest-chain packet]
  (when (and (has-channel-between? source-chain dest-chain)
             (contains? (packets-between chain-states source-chain dest-chain) packet))
    (let [source (get chain-states source-chain)
          [new-dest ack] (on-recv-packet (get chain-states dest-chain) packet)
          new-source (assoc source
                            :out-packets (disj (:out-packets source) packet)
                            :received-but-unacknowledged-packets (conj (:received-but-unacknowledged-packets source) packet)
                            :in-acknowledgements (conj (:in-acknowledgements source) ack))]
      (-> chain-states (assoc dest-chain new-dest) (assoc source-chain new-source)))))

(defn timeout-packet
  "timeoutPacket, of the drawn packet."
  [chain-states source-chain dest-chain packet]
  (when (and (has-channel-between? source-chain dest-chain)
             (contains? (packets-between chain-states source-chain dest-chain) packet))
    (let [source (get chain-states source-chain)]
      (assoc chain-states source-chain
             (assoc source
                    :out-packets (disj (:out-packets source) packet)
                    :in-timeouts (conj (:in-timeouts source) packet))))))

(defn receive-ack
  "receiveAck, of the drawn acknowledgement."
  [chain-states chain acknowledgement]
  (let [state (get chain-states chain)]
    (when (contains? (:in-acknowledgements state) acknowledgement)
      (assoc chain-states chain
             (assoc (on-acknowledge-packet state (:packet acknowledgement) acknowledgement)
                    :in-acknowledgements (disj (:in-acknowledgements state) acknowledgement))))))

(defn receive-timeout
  "receiveTimeout, of the drawn timed out packet."
  [chain-states chain packet]
  (let [state (get chain-states chain)]
    (when (contains? (:in-timeouts state) packet)
      (assoc chain-states chain
             (assoc (on-timeout-packet state packet)
                    :in-timeouts (disj (:in-timeouts state) packet))))))

(def atom-denom "ATOM." {:base-denom "atom" :path []})
(def user-accounts "USER_ACCOUNTS." #{"alice" "bob" "charlie"})
(def escrow-account "ESCROW_ACCOUNT." "escrow_account")

(def initial
  "init's chainStates: every account is empty but alice's 100 ATOM on A."
  (into {} (for [chain chains]
             [chain {:bank (if (= chain "A") {"alice" {atom-denom 100}} {})
                     :channels (get channel-counterparties chain)
                     :channel-escrow-addresses (into {} (for [c (keys (get channel-counterparties chain))] [c escrow-account]))
                     :out-packets #{}
                     :received-but-unacknowledged-packets #{}
                     :in-acknowledgements #{}
                     :in-timeouts #{}}])))

(defn- init [_] [:ready initial])
