(ns writ.spec-demo.latch
  "Signing in through private steps.")

(def ^:private accounts
  {1 {:name "Ada"}
   2 {:name "Bob"}})

(defn- find-account [{:keys [user-id pin]}]
  (if-let [a (get accounts user-id)]
    [:found {:account a :pin pin}]
    [:unknown {:user-id user-id}]))

(defn- check-pin [{:keys [account pin]}]
  (if (< 999 pin 10000)
    [:ok {:user (:name account)}]
    [:bad-pin {:pin pin}]))
