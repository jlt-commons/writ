(ns writ.spec-demo.badge
  "Looking a guest up for a badge.  The spec promises the badge number
  is a string, but the code passes the guest's id on as it is.")

(defn lookup [{:keys [guest]}]
  (if (pos? (:id guest))
    [:found {:name (:name guest) :number (:id guest)}]
    [:unknown {:reason :unknown}]))
