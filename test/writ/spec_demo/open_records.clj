(ns writ.spec-demo.open-records
  "Plain fns over a record, for laws that read keys a record type does not name
  (writ.open-records-test).")

(defn bump [m] (update m :a inc))

(defn size [m] (count m))

(defn inner-size [o] (count (:in o)))

(defn opt-inner-size [o] (count (:in o)))
