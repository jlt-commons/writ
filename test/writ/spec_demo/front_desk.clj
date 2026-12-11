(ns writ.spec-demo.front-desk
  "Turning away a request whose user id is not positive before it is
  signed up by onboarding.")

(defn screen [{:keys [request] :as in}]
  (if (pos? (:user-id request))
    [:ok in]
    [:banned {:reason :banned}]))
