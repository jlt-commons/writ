(ns writ.spec-demo.descent
  "A craft that circles down a level a turn until it is on the ground.")

(defn launch [{:keys [n]}]
  [:ok {:n (if (neg? n) 0 n)}])

(defn circle [{:keys [n] :as s}]
  (if (pos? n)
    [:again (assoc s :n (dec n))]
    [:landed s]))
