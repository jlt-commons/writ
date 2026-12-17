(ns writ.spec-demo.seat-chain
  "Selling a seat with no driver, each step calling the next itself, over two atoms the
  steps share: the seats sold, which `issue` counts, and the takings, which nothing here
  adds to (seat-chain-first does).")

(def sold (atom 0))
(def takings (atom 0))

(defn issue [{:keys [seat paid]}]
  (swap! sold inc)
  [:issued {:seat seat :receipt paid}])

(defn pay [{:keys [seat paid] :as o}]
  (if (>= paid 50)
    (issue o)
    [:short {:seat seat :owed (- 50 paid)}]))

(defn reserve [{:keys [seat] :as order}]
  (if (< @sold 100)
    (pay order)
    [:full {:seat seat}]))
