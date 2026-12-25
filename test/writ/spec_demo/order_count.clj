(ns writ.spec-demo.order-count
  "A profile page that hands the join the number of a user's orders, not
  the orders: its spec says fetch-orders' :ok passes on their count.
  `run` routes; `run-raw` hands the orders on as they are and `run-off`
  one more than their count, both other than the spec says.")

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

(defn render [[user n]]
  [:ok {:name (:name user) :count n}])

(defn run [req]
  (let [[o v] (start req)]
    (case o
      :bad [:failed v]
      :ok (let [u (future (fetch-user v))
                os (future (fetch-orders v))
                [ou uv] @u
                [oo ov] @os]
            (case ou
              :error [:failed uv]
              :ok (case oo
                    :error [:failed ov]
                    :ok (let [[_ page] (render [uv (count ov)])]
                          [:done page])))))))

(defn- run-raw [req]
  (let [[o v] (start req)]
    (case o
      :bad [:failed v]
      :ok (let [u (future (fetch-user v))
                os (future (fetch-orders v))
                [ou uv] @u
                [oo ov] @os]
            (case ou
              :error [:failed uv]
              :ok (case oo
                    :error [:failed ov]
                    :ok (let [[_ page] (render [uv ov])]
                          [:done page])))))))

(defn- run-off [req]
  (let [[o v] (start req)]
    (case o
      :bad [:failed v]
      :ok (let [u (future (fetch-user v))
                os (future (fetch-orders v))
                [ou uv] @u
                [oo ov] @os]
            (case ou
              :error [:failed uv]
              :ok (case oo
                    :error [:failed ov]
                    :ok (let [[_ page] (render [uv (inc (count ov))])]
                          [:done page])))))))
