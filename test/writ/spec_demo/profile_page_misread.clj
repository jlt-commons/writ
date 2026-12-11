(ns writ.spec-demo.profile-page-misread
  "A profile page whose render reads the user's :email, which neither
  fetch passes on: what the join hands render is the vector of the
  user, {:name ..}, and the orders.")

(def ^:private users {1 {:name "Ada"} 2 {:name "Bob"}})

(def ^:private orders {1 [{:id 10 :total 30}] 3 []})

(defn start [{:keys [user-id]}]
  (if (pos? user-id)
    [:ok {:user-id user-id}]
    [:bad {:error :bad-id}]))

(defn fetch-user [{:keys [user-id]}]
  (if-let [u (get users user-id)]
    [:ok {:name (:name u)}]
    [:error {:error :no-user}]))

(defn fetch-orders [{:keys [user-id]}]
  (if-let [os (get orders user-id)]
    [:ok os]
    [:error {:error :no-orders}]))

(defn render [[user os]]
  [:ok {:name (:email user) :count (count os)}])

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
                    :ok (let [[_ page] (render [uv ov])]
                          [:done page])))))))
