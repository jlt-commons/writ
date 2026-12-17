(ns writ.spec-demo.pair-split
  "Two branches at once, each counting in a var of its own: left counts a,
  right counts b and then looks again.  Neither reads the other's var, so
  they do not interfere, but a law of the vars at one branch's step still
  sees what the other branch did meanwhile.")

(def a (atom 0))

(def b (atom 0))

(defn start [{:keys [n]}] [:ok n])

(defn left [n] (swap! a inc) [:ok n])

(defn right [n] (swap! b inc) [:ok n])

(defn right-again [n] [:ok n])

(defn finish [[x y]] [:ok (+ x y)])

(defn run
  "The steps in one of the orders the spec allows."
  [req]
  (let [[_ n] (start req)
        [_ x] (left n)
        [_ m] (right n)
        [_ y] (right-again m)
        [_ t] (finish [x y])]
    [:done t]))
