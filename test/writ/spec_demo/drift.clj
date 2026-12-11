(ns writ.spec-demo.drift
  "A craft that circles until its count is even, its next count worked
  out by a helper writ does not read.  An odd count circles for ever.")

(defn- next-lap [s]
  (update s :n + 2))

(defn launch [{:keys [n]}]
  [:ok {:n n}])

(defn circle [{:keys [n] :as s}]
  (if (even? n)
    [:landed s]
    [:again (next-lap s)]))
