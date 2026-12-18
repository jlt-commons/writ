(ns writ.spec-demo.quint-coin
  "quint's examples/tutorials/coin.qnt (Apache-2.0, Copyright 2023 Informal Systems; Igor
  Konnov): the Solidity subcurrency example.  The state is {:minter addr :balances {addr
  n}}; balances are big integers up to 2^256 - 1, as quint's.")

(def max-uint
  "MAX_UINT = 2^256 - 1."
  115792089237316195423570985008687907853269984665640564039457584007913129639935N)

(defn uint?
  "isUInt."
  [i]
  (and (<= 0 i) (<= i 115792089237316195423570985008687907853269984665640564039457584007913129639935N)))

(def addrs #{"null" "alice" "bob" "charlie" "eve"})

(defn- init
  "quint's `init`: the minter drawn (the input), every balance 0."
  [{:keys [minter]}]
  [:ready {:minter minter :balances {"null" 0 "alice" 0 "bob" 0 "charlie" 0 "eve" 0}}])

(defn can-mint?
  "mint's requires: the sender is the minter and the new balance fits."
  [s sender receiver amount]
  (and (= sender (:minter s)) (uint? (+ (get-in s [:balances receiver]) amount))))

(defn mint [s receiver amount]
  (update-in s [:balances receiver] + amount))

(defn can-send?
  "send's requires."
  [s sender receiver amount]
  (let [b (:balances s)]
    (and (not (> amount (get b sender)))
         (or (= sender receiver)
             (and (uint? (- (get b sender) amount)) (uint? (+ (get b receiver) amount)))))))

(defn send-coins [s sender receiver amount]
  (if (= sender receiver)
    s
    (-> s (update-in [:balances sender] - amount) (update-in [:balances receiver] + amount))))
