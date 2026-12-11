(ns writ.spec-demo.drawer-loose
  "writ.spec-demo.drawer, but a refund pays out whatever is asked, so the
  drawer's cash can go below nothing, and a sale counts itself twice.")

(def ^:private cash (atom 100))
(def ^:private sales (atom 0))

(defn- classify [{:keys [kind amount] :as o}]
  (cond (not (pos? amount)) [:bad o]
        (= kind :sale) [:sale o]
        :else [:refund o]))

(defn- record-sale! [] (swap! sales inc) (swap! sales inc))

(defn- take-cash [{:keys [amount] :as o}]
  (swap! cash + amount)
  (record-sale!)
  [:paid (assoc o :drawer @cash)])

(defn- give-cash [{:keys [amount] :as o}]
  (if (<= amount (+ @cash 1000))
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
