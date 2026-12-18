(ns writ.spec-demo.quint-cosmos-bank
  "quint's examples/cosmos/bank (Apache-2.0, Copyright 2022 Informal Systems), bank.qnt's
  send keeper and module bankTest.  Coins are {denom amount}; a context is {:block-time
  :accounts #{addr} :balances {addr coins} :params}; a keeper's result is [:ok ctx] or
  [:err msg], quint's BankOk and BankErr.  The state is {:supply {denom n} :balances {addr
  coins} :last-error msg}.")

(def max-int256
  "MAX_INT256 = 2^256 - 1."
  115792089237316195423570985008687907853269984665640564039457584007913129639935N)

(def addrs #{"king" "donkeykong" "peaches" "mario"})

(def denoms #{"banana" "burger"})

(defn get-all-balances
  "ViewKeeper::GetAllBalances."
  [ctx addr]
  (get (:balances ctx) addr {}))

(defn- get-or-0 [coins d] (get coins d 0))

(defn send-coins
  "SendKeeper::SendCoins: a denom the sender holds no more of than it sends leaves its
  balances, as do those of the sender's denoms not sent that are not positive."
  [ctx from to amt]
  (let [from-coins (get-all-balances ctx from)]
    (if (some (fn [[d n]] (or (not (contains? from-coins d)) (< (get from-coins d) n))) amt)
      [:err "invalid coins or insufficient funds"]
      (let [sub-coins (into {} (for [[d n] from-coins :when (> n (get-or-0 amt d))] [d (- n (get-or-0 amt d))]))
            to-coins (get-all-balances ctx to)
            add-coins (into {} (for [d (into (set (keys to-coins)) (keys amt))]
                                 [d (+ (get-or-0 to-coins d) (get-or-0 amt d))]))]
        (if (some #(> % max-int256) (vals add-coins))
          [:err "overflow"]
          [:ok (assoc ctx
                      :balances (if (= from to)
                                  (:balances ctx)
                                  (assoc (:balances ctx) from sub-coins to add-coins))
                      :accounts (conj (:accounts ctx) to))])))))

(defn state->ctx
  "stateToCtx."
  [s time]
  {:block-time time :accounts (set (keys (:balances s))) :balances (:balances s)
   :params {:send-enabled #{} :default-send-enabled true}})

(defn- init
  "bankTest's `init`: 10000 of each denom, all the king's."
  [_]
  [:ready {:supply {"banana" 10000 "burger" 10000}
           :balances {"king" {"banana" 10000 "burger" 10000}}
           :last-error ""}])

(defn bank-send
  "bankTest's send: the balances sent, or the error kept."
  [s from to coins]
  (let [[tag x] (send-coins (state->ctx s 0) from to coins)]
    (if (= :ok tag)
      (assoc s :balances (:balances x) :last-error "")
      (assoc s :last-error x))))
