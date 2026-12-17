(ns writ.spec-demo.seat-chain-first
  "seat-chain, but `pay-first` adds the fare to the takings in its own code before it calls
  `issue`.")

(def sold (atom 0))
(def takings (atom 0))

(defn issue [{:keys [seat paid]}]
  (swap! sold inc)
  [:issued {:seat seat :receipt paid}])

(defn pay-first [{:keys [seat paid] :as o}]
  (if (>= paid 50)
    (do (swap! takings + paid) (issue o))
    [:short {:seat seat :owed (- 50 paid)}]))

(defn reserve-first [{:keys [seat] :as order}]
  (if (< @sold 100)
    (pay-first order)
    [:full {:seat seat}]))
