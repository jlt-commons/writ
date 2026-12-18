(ns writ.spec-demo.huge-draw
  "A state an event's parameters, drawn from huge sets, must fit: a bid of at most the
  balance, above the highest bid, from 0..2^256-1, and balances moved about with the sum
  kept, each from 0..1024.")

(def max-uint
  "2^256 - 1."
  115792089237316195423570985008687907853269984665640564039457584007913129639935N)

(def addrs #{"a" "b"})

(defn- init [_] [:ready {:balance 21 :high 0 :bals {"a" 3 "b" 4}}])

(defn can-bid? [s v] (and (> v (:high s)) (<= v (:balance s))))

(defn bid [s v] (assoc s :high v))

(defn can-rebalance? [s m] (= (reduce + (vals m)) (reduce + (vals (:bals s)))))

(defn rebalance [s m] (assoc s :bals m))
