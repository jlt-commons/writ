(ns writ.spec-demo.tally-light
  "A walk light that counts the walkers it saw, in a var of its own.")

(def seen (atom 0))

(defn pick [{:keys [n]}]
  (swap! seen inc)
  (if (pos? n) [:green {:lane 1}] [:red {:lane 0}]))

(defn signal [walker] (pick walker))
