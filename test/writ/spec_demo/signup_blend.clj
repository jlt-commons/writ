(ns writ.spec-demo.signup-blend
  "Signing a user up where fetch-profile merges a stored record over the
  session, and the record carries a token of its own: the frame is not
  one writ reads from the code, so only the `changes` law sees the
  token change.")

(def ^:private profiles
  {1 {:id 1 :email "ada@example.com" :name "Ada"}
   2 {:id 2 :email "bob@example.com" :name "Bob"}})

(defn- record-of [p] {:profile p :token "stored"})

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
    [:found (merge session (record-of p))]
    [:not-found {:error :not-found}]))
