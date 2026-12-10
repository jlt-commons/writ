(ns writ.spec-demo.checkin
  "Checking a guest in.  One path of the room lookup returns :waitlist,
  an outcome the spec's graph does not have.")

(defn- room-for [guest]
  (cond (:vip guest) [:suite guest]
        (pos? (:nights guest)) [:room guest]
        :else [:waitlist guest]))

(defn find-booking [{:keys [guest]}]
  (if (nil? guest)
    [:missing {:error :no-booking}]
    (room-for guest)))

(defn hand-key [guest]
  [:keyed {:guest guest}])
