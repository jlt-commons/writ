(ns writ.spec-demo.drawer-pair
  "Steps at once over shared state: two tills that ring a sale each,
  two that only look at the drawer, and a race of two refunds.")

(def ^:private cash (atom 100))

(defn start [{:keys [amount] :as o}]
  (if (pos? amount) [:ok o] [:bad o]))

(defn ring-a [{:keys [amount]}] (swap! cash + amount) [:ok amount])
(defn ring-b [{:keys [amount]}] (swap! cash + amount) [:ok amount])
(defn look-a [_] [:ok @cash])
(defn look-b [_] [:ok @cash])
(defn refund-a [{:keys [amount]}] (swap! cash - amount) [:ok amount])
(defn refund-b [{:keys [amount]}] [:ok amount])

(defn total [[a b]] [:ok (+ a b)])
