(ns writ.spec-demo.loiter
  "orbit, with private steps: a craft that circles until its count is
  even.")

(defn- launch [{:keys [n]}]
  [:ok {:n n}])

(defn- circle [{:keys [n] :as s}]
  (if (even? n)
    [:landed s]
    [:again s]))
