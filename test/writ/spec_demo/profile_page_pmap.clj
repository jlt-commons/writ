(ns writ.spec-demo.profile-page-pmap
  "The profile page with the fetches run by pmap over the steps.")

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
      :ok (let [[[ou uv] [oo ov]] (pmap (fn [step] (step v)) [fetch-user fetch-orders])]
            (case ou
              :error [:failed uv]
              :ok (case oo
                    :error [:failed ov]
                    :ok (let [[_ page] (render [uv ov])]
                          [:done page])))))))
