(ns writ.spec-demo.spiral
  "A craft that circles, two laps a turn, until its count is even.  An odd
  count circles for ever.")

(defn launch [{:keys [n]}]
  [:ok {:n n}])

(defn circle [{:keys [n] :as s}]
  (if (even? n)
    [:landed s]
    [:again (assoc s :n (+ n 2))]))
