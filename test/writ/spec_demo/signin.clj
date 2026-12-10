(ns writ.spec-demo.signin
  "Signing a user in.  The steps return plain maps, not tagged values:
  the spec says which outcome each map is.")

(def ^:private accounts
  {1 {:name "Ada"}
   2 {:name "Bob"}})

(defn find-account [{:keys [user-id pin]}]
  (if-let [a (get accounts user-id)]
    {:account a :pin pin}
    {:error :unknown-user}))

(defn check-pin [{:keys [account pin]}]
  (if (< 999 pin 10000)
    {:user (:name account)}
    {:error :bad-pin}))
