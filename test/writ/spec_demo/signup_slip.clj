(ns writ.spec-demo.signup-slip
  "signup with four slips, one per step law that catches it: Bob's
  profile carries Ada's id, validate-session turns away long tokens
  rather than blank ones, the token is dropped when the profile is
  found, and parse-request turns away a user id of zero rather than a
  negative one.")

(def ^:private profiles
  {1 {:id 1 :email "ada@example.com" :name "Ada"}
   2 {:id 1 :email "bob@example.com" :name "Bob"}})

(defn parse-request [{:keys [request]}]
  (if (zero? (:user-id request))
    [:bad {:error :malformed}]
    [:ok {:user-id (:user-id request) :token (:token request)}]))

(defn validate-session [session]
  (if (< (count (:token session)) 8)
    [:authorized session]
    [:unauthorized {:error :unauthorized}]))

(defn fetch-profile [session]
  (if-let [p (get profiles (:user-id session))]
    [:found (assoc (dissoc session :token) :profile p)]
    [:not-found {:error :not-found}]))
