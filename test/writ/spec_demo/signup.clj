(ns writ.spec-demo.signup
  "Signing a user up, as onboarding does, with a profile that carries its
  user's id.  fetch-profile adds the profile to the session it is given
  and keeps the rest.")

(def ^:private profiles
  {1 {:id 1 :email "ada@example.com" :name "Ada"}
   2 {:id 2 :email "bob@example.com" :name "Bob"}})

(defn parse-request [{:keys [request]}]
  (if (neg? (:user-id request))
    [:bad {:error :malformed}]
    [:ok {:user-id (:user-id request) :token (:token request)}]))

(defn validate-session [session]
  (if (seq (:token session))
    [:authorized session]
    [:unauthorized {:error :unauthorized}]))

(defn fetch-profile [session]
  (if-let [p (get profiles (:user-id session))]
    [:found (assoc session :profile p)]
    [:not-found {:error :not-found}]))
