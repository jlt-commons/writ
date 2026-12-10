(ns writ.spec-demo.onboarding
  "Signing a user up from a request.  Each step returns [outcome value];
  the profile lookup is faked with data.")

(def ^:private profiles
  {1 {:email "ada@example.com" :name "Ada"}
   2 {:email "bob@example.com" :name "Bob"}})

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
    [:found {:profile p}]
    [:not-found {:error :not-found}]))
