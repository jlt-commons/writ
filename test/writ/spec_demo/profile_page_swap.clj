(ns writ.spec-demo.profile-page-swap
  "A profile page that fails with the wrong error: where the orders are
  not found it passes on the user.")

(def ^:private users {1 {:name "Ada"} 2 {:name "Bob"}})

(def ^:private orders {1 [{:id 10 :total 30}] 3 []})

(defn start [{:keys [user-id]}]
  (if (pos? user-id)
    [:ok {:user-id user-id}]
    [:bad {:error :bad-id}]))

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

(defn run [req]
  (let [[o v] (start req)]
    (case o
      :bad [:failed v]
      :ok (let [[[ou uv] [oo ov]] (pvalues (fetch-user v) (fetch-orders v))]
            (case ou
              :error [:failed uv]
              :ok (case oo
                    :error [:failed uv]
                    :ok (let [[_ page] (render [uv ov])]
                          [:done page])))))))
