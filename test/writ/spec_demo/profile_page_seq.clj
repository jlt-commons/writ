(ns writ.spec-demo.profile-page-seq
  "The profile page with the fetches one after the other: the orders are
  not fetched when the user is not found, which the join allows, since
  it fails with the first step that is not :ok either way.")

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
      :ok (let [[ou uv] (fetch-user v)]
            (case ou
              :error [:failed uv]
              :ok (let [[oo ov] (fetch-orders v)]
                    (case oo
                      :error [:failed ov]
                      :ok (let [[_ page] (render [uv ov])]
                            [:done page]))))))))
