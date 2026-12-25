(ns writ.spec-demo.order-count-partial
  "A profile page that renders what it has, the orders' count or 0 when
  they are missing: its spec gives the join a combination, and says what
  fetch-orders hands it for each of its outcomes.")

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
      :ok (let [[[ou uv] [oo ov]] (pvalues (fetch-user v) (fetch-orders v))]
            (case ou
              :error [:failed [uv (if (= :ok oo) (count ov) 0)]]
              :ok (let [[_ page] (render [uv (if (= :ok oo) (count ov) 0)])]
                    [:done page]))))))
