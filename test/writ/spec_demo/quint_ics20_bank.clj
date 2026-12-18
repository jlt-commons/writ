(ns writ.spec-demo.quint-ics20-bank
  "quint's examples/cosmos/ics20/bank.qnt (Apache-2.0, Copyright 2023 Informal Systems;
  Thomas Pani), the bank module ICS-020 assumes, and module bankTests.  A denomination is
  a DenomTrace {:path [hop ..] :base-denom s}; accounts are {addr {denom amount}}; an
  operation returns {:success :accounts}.  The state is {:state accounts :error}.")

(defn- to-denom
  "toDenom."
  [base-denom]
  {:base-denom base-denom :path []})

(defn- get-balances
  "getBalances."
  [accounts addr]
  (get accounts addr {}))

(defn- get-balance
  "getBalance."
  [balances denom]
  (get balances denom 0))

(defn- add-to-balance [accounts address denom amount]
  (let [coins (get-balances accounts address)]
    (assoc accounts address (assoc coins denom (+ (get-balance coins denom) amount)))))

(defn- burn-coins
  "BurnCoins: fails iff amount is more than the sender's balance."
  [accounts sender denom amount]
  (if (>= (get-balance (get-balances accounts sender) denom) amount)
    {:success true :accounts (add-to-balance accounts sender denom (- amount))}
    {:success false :accounts accounts}))

(defn- mint-coins
  "MintCoins: fails iff amount < 0."
  [accounts receiver denom amount]
  (if (>= amount 0)
    {:success true :accounts (add-to-balance accounts receiver denom amount)}
    {:success false :accounts accounts}))

(defn- transfer-coins
  "TransferCoins: fails iff amount is negative or more than the sender's balance."
  [accounts sender receiver denom amount]
  (if (and (>= amount 0) (>= (get-balance (get-balances accounts sender) denom) amount))
    {:success true :accounts (-> accounts (add-to-balance sender denom (- amount)) (add-to-balance receiver denom amount))}
    {:success false :accounts accounts}))

(def atom-denom (to-denom "atom"))

(defn- init
  "bankTests' `init`: alice, bob and charlie hold 10 ATOM each."
  [_]
  [:ready {:state {"alice" {atom-denom 10} "bob" {atom-denom 10} "charlie" {atom-denom 10}} :error false}])

(defn- after [s r] {:state (:accounts r) :error (or (:error s) (not (:success r)))})

(defn burn [s sender denom amount] (after s (burn-coins (:state s) sender denom amount)))

(defn mint [s receiver denom amount] (after s (mint-coins (:state s) receiver denom amount)))

(defn transfer [s sender receiver denom amount] (after s (transfer-coins (:state s) sender receiver denom amount)))
