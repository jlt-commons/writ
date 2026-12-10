(ns writ.spec-demo.orbit
  "A craft that circles until its count is even.  An odd count circles
  for ever.")

(defn launch [{:keys [n]}]
  [:ok {:n n}])

(defn circle [{:keys [n] :as s}]
  (if (even? n)
    [:landed s]
    [:again s]))
