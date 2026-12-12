(ns writ.spec-demo.drawer
  "A cash drawer: a sale takes money in, a refund pays money out.  The
  cash in the drawer and the count of sales are state the steps share,
  atoms the spec declares with `vars`.")

(def ^:private cash (atom 100))
(def ^:private sales (atom 0))

(defn- classify [{:keys [kind amount] :as o}]
  (cond (not (pos? amount)) [:bad o]
        (= kind :sale) [:sale o]
        :else [:refund o]))

(defn- record-sale! [] (swap! sales inc))

(defn- take-cash [{:keys [amount] :as o}]
  (swap! cash + amount)
  (record-sale!)
  [:paid (assoc o :drawer @cash)])

(defn- give-cash [{:keys [amount] :as o}]
  (if (<= amount @cash)
    (do (swap! cash - amount)
        [:refunded (assoc o :drawer @cash)])
    [:short o]))

(defn ring [order]
  (let [[o v] (classify order)]
    (case o
      :bad [:rejected v]
      :sale (let [[_ p] (take-cash v)] [:done p])
      :refund (let [[o2 r] (give-cash v)]
                (case o2
                  :refunded [:done r]
                  :short [:rejected r])))))
