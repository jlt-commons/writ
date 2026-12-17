(ns writ.spec-demo.pair-bump
  "Two branches at once bump a shared total: one adds one twice, the other
  doubles it.  The order they run in decides the total, 2, 3 or 4 from 0:
  their updates interfere, so only every interleaving of them says what the
  join may see.")

(def total (atom 0))

(defn start [{:keys [n]}] [:ok n])

(defn bump [n] (swap! total inc) [:ok n])

(defn bump-again [n] (swap! total inc) [:ok n])

(defn twice [n] (swap! total * 2) [:ok n])

(defn settle [[a b]] [:ok (+ a b @total)])

(defn run
  "The steps in one of the orders the spec allows: the branches run at
  once, and any order of their steps is one they may take."
  [req]
  (let [[_ n] (start req)
        [_ m] (bump n)
        [_ a] (bump-again m)
        [_ b] (twice n)
        [_ t] (settle [a b])]
    [:done t]))
