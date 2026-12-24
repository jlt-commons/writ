(ns writ.spec-demo.lazy-vars
  "A step that counts in a var, for a spec namespace that does not load it: only
  writ.spec-demo.lazy-vars-mc-spec names it, and nothing else requires it.")

(def hits (atom 0))

(defn start [{:keys [n]}] [:ok n])

(defn bump [n] (swap! hits inc) [:ok n])

(defn run
  "The steps in the order the spec gives."
  [req]
  (let [[_ n] (start req)
        [_ m] (bump n)]
    [:done m]))
