(ns writ.spec-demo.box-office
  "A box office: let a buyer in, sell them a seat through the ticket
  desk, a behaviour spec of its own, and print what it sold.  `run`
  routes, calling the desk by its driver, `sell`; `meddle` raises what
  is paid before the desk sees it, and `fiddle` changes the seat the desk
  sold before printing it."
  (:require [writ.spec-demo.ticket-desk :as desk]))

(defn admit [{:keys [seat paid]}]
  (if (pos? seat)
    [:in {:seat seat :paid paid}]
    [:out {:seat seat}]))

(defn print-ticket [{:keys [seat receipt]}]
  [:printed {:seat seat :receipt receipt}])

(defn run [buyer]
  (let [[o v] (admit buyer)]
    (case o
      :out [:turned-away v]
      :in (let [[o2 b] (desk/sell v)]
            (case o2
              :refused [:turned-away b]
              :booked (let [[_ t] (print-ticket b)] [:done t]))))))

(defn- meddle [buyer]
  (let [[o v] (admit buyer)]
    (case o
      :out [:turned-away v]
      :in (let [[o2 b] (desk/sell (assoc v :paid 100))]
            (case o2
              :refused [:turned-away b]
              :booked (let [[_ t] (print-ticket b)] [:done t]))))))

(defn- fiddle [buyer]
  (let [[o v] (admit buyer)]
    (case o
      :out [:turned-away v]
      :in (let [[o2 b] (desk/sell v)]
            (case o2
              :refused [:turned-away b]
              :booked (let [[_ t] (print-ticket (assoc b :seat 0))] [:done t]))))))
