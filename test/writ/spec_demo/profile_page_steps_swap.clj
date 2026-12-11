(ns writ.spec-demo.profile-page-steps-swap
  "As profile-page-steps, but start renders the orders before the user,
  which is not the vector the join passes on.")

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
          u (future (fetch-user v))
          os (future (fetch-orders v))
          [ou uv] @u
          [oo ov] @os]
      (case ou
        :error [:error uv]
        :ok (case oo
              :error [:error ov]
              :ok (render [ov uv]))))
    [:bad {:error :bad-id}]))
