(ns writ.spec-demo.quint-ics20-spec
  "quint's examples/cosmos/ics20/ics20.qnt, module ics20Test: step draws a source chain and
  another as destination, then sends 1 to 10 ATOM between two users, receives or times out
  a packet in flight, or receives an acknowledgement or a timeout.  BalanceNonNegative
  holds over every state of its type, by induction."
  (:require [writ.spec :refer [spec graph invariant ann refine]]
            [writ.spec-demo.quint-ics20 :as i]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-ics20
  "ICS-20 fungible token transfer between three chains."
  {:in {} :out {}})

(refine Channel (Or "channelToA" "channelToB" "channelToC"))
(refine Address (Or "alice" "bob" "charlie" "darwin" "escrow_account"))
(refine Hop {:port (Or "transfer") :channel Channel})
(refine Denom {:base-denom (Or "atom" "eth") :path (Vec Hop)})
(refine Data {:denom Denom :amount Int :sender Address :receiver Address :memo String})

;; A chain's channels and escrow addresses are those init gives it, which no action
;; changes, and the packets it holds, in flight, received, timed out or acknowledged, are
;; ones it sent: over one of its channels, to the counterparty that names it.
(refine ChannelsA (Closed {"channelToB" (Or "channelToA") "channelToC" (Or "channelToA")}))
(refine EscrowsA (Closed {"channelToB" (Or "escrow_account") "channelToC" (Or "escrow_account")}))
(refine PacketA {:data Data :source-port (Or "transfer") :source-channel (Or "channelToB" "channelToC")
                 :dest-port (Or "transfer") :dest-channel (Or "channelToA")})
(refine AckA {:success Bool :error-message String :packet PacketA})
(refine ChainA {:bank (Map Address (Map Denom Int))
                 :channels ChannelsA
                 :channel-escrow-addresses EscrowsA
                 :out-packets (Set PacketA)
                 :received-but-unacknowledged-packets (Set PacketA)
                 :in-acknowledgements (Set AckA)
                 :in-timeouts (Set PacketA)})

(refine ChannelsB (Closed {"channelToA" (Or "channelToB") "channelToC" (Or "channelToB")}))
(refine EscrowsB (Closed {"channelToA" (Or "escrow_account") "channelToC" (Or "escrow_account")}))
(refine PacketB {:data Data :source-port (Or "transfer") :source-channel (Or "channelToA" "channelToC")
                 :dest-port (Or "transfer") :dest-channel (Or "channelToB")})
(refine AckB {:success Bool :error-message String :packet PacketB})
(refine ChainB {:bank (Map Address (Map Denom Int))
                 :channels ChannelsB
                 :channel-escrow-addresses EscrowsB
                 :out-packets (Set PacketB)
                 :received-but-unacknowledged-packets (Set PacketB)
                 :in-acknowledgements (Set AckB)
                 :in-timeouts (Set PacketB)})

(refine ChannelsC (Closed {"channelToA" (Or "channelToC") "channelToB" (Or "channelToC")}))
(refine EscrowsC (Closed {"channelToA" (Or "escrow_account") "channelToB" (Or "escrow_account")}))
(refine PacketC {:data Data :source-port (Or "transfer") :source-channel (Or "channelToA" "channelToB")
                 :dest-port (Or "transfer") :dest-channel (Or "channelToC")})
(refine AckC {:success Bool :error-message String :packet PacketC})
(refine ChainC {:bank (Map Address (Map Denom Int))
                 :channels ChannelsC
                 :channel-escrow-addresses EscrowsC
                 :out-packets (Set PacketC)
                 :received-but-unacknowledged-packets (Set PacketC)
                 :in-acknowledgements (Set AckC)
                 :in-timeouts (Set PacketC)})

(refine ChainStates (Closed {"A" ChainA "B" ChainB "C" ChainC}))

(graph
  init {:ready ics20}
  ics20 {:send-packet ics20, :receive-packet ics20, :timeout-packet ics20, :receive-ack ics20, :receive-timeout ics20})

(ann ics20 [ChainStates -> Any])

(def routes
  "step's draw of sourceChain and destChain: the chains, two by two."
  (set (for [a i/chains, b i/chains :when (not= a b)] [a b])))

(def user-pairs
  "step's draw of sourceAddr and destAddr: two users."
  (set (for [a i/user-accounts, b i/user-accounts :when (not= a b)] [a b])))

(defn acks "receiveAck's draw." [s {:keys [chain]}] (:in-acknowledgements (get s chain)))

(defn timeouts "receiveTimeout's draw." [s {:keys [chain]}] (:in-timeouts (get s chain)))

(defmacro step-events
  "ics20Test's step, as the `on` of a spec of quint-ics20's graph.  The expansion is the
  form as written here, so the spec it is used in aliases writ.spec-demo.quint-ics20 as
  i and writ.spec.nondet as nd."
  []
  (list 'writ.spec/on 'ics20
        '{:send-packet     {:with {route writ.spec-demo.quint-ics20-spec/routes amount (nd/interval 1 10) users writ.spec-demo.quint-ics20-spec/user-pairs}
                            :by   (fn [st {[from to] :route [sender receiver] :users amount :amount}]
                                    (i/send-packet st from to i/atom-denom amount sender receiver))}
          :receive-packet  {:with {route writ.spec-demo.quint-ics20-spec/routes packet (fn [st {[from to] :route}] (i/packets-between st from to))}
                            :by   (fn [st {[from to] :route packet :packet}] (i/receive-packet st from to packet))}
          :timeout-packet  {:with {route writ.spec-demo.quint-ics20-spec/routes packet (fn [st {[from to] :route}] (i/packets-between st from to))}
                            :by   (fn [st {[from to] :route packet :packet}] (i/timeout-packet st from to packet))}
          :receive-ack     {:with {chain i/chains ack (fn [st v] (writ.spec-demo.quint-ics20-spec/acks st v))}
                            :by   (fn [st {:keys [chain ack]}] (i/receive-ack st chain ack))}
          :receive-timeout {:with {chain i/chains packet (fn [st v] (writ.spec-demo.quint-ics20-spec/timeouts st v))}
                            :by   (fn [st {:keys [chain packet]}] (i/receive-timeout st chain packet))}}))

(step-events)

(defn get-balance-in
  "getBalanceIn."
  [chain-states chain account denom]
  (get (get (:bank (get chain-states chain)) account {}) denom 0))

(defn set-balance-in
  "setBalanceIn."
  [chain-states chain account denom amount]
  (update-in chain-states [chain :bank account] assoc denom amount))

(defn send-transfer
  "sendTransfer: sendPacket, then receivePacket, then receiveAck, each drawing the only
  packet or acknowledgement there is; nil when one is not enabled or a draw is not unique."
  [chain-states source-chain dest-chain denom amount sender receiver]
  (let [only (fn [xs] (when (= 1 (count xs)) (first xs)))]
    (when-let [s1 (i/send-packet chain-states source-chain dest-chain denom amount sender receiver)]
      (when-let [p (only (i/packets-between s1 source-chain dest-chain))]
        (when-let [s2 (i/receive-packet s1 source-chain dest-chain p)]
          (when-let [a (only (:in-acknowledgements (get s2 source-chain)))]
            (i/receive-ack s2 source-chain a)))))))

(defn balance-non-negative?
  "BalanceNonNegative: every user's ATOM balance on every chain."
  [s]
  (every? (fn [chain] (every? (fn [addr] (<= 0 (get-balance-in s chain addr i/atom-denom))) i/user-accounts))
          i/chains))

(invariant balance-non-negative {ics20 balance-non-negative?})
