(ns writ.spec-demo.profile-page-chain
  "A profile page whose first step calls the fetches itself, and no fn
  routes the rest, but it drops the orders and returns the user's fetch
  as it is: it never joins them, nor renders.")

(def ^:private users {1 {:name "Ada"} 2 {:name "Bob"}})

(def ^:private orders {1 [{:id 10 :total 30}] 3 []})

(defn fetch-user [{:keys [user-id]}]
  (if-let [u (get users user-id)]
    [:ok u]
    [:error {:error :no-user}]))

(defn fetch-orders [{:keys [user-id]}]
  (if-let [os (get orders user-id)]
    [:ok os]
    [:error {:error :no-orders}]))

(defn render [[user os]]
  [:ok {:name (:name user) :count (count os)}])

(defn start [{:keys [user-id]}]
  (if (pos? user-id)
    (let [v {:user-id user-id}
          _ (fetch-orders v)]
      (fetch-user v))
    [:bad {:error :bad-id}]))
