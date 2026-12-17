(ns writ.spec-demo.pair-ack
  "Two branches at once: one waits for an acknowledgement from outside,
  counted in a var, while the other computes.")

(def acks (atom 0))

(defn start [{:keys [n]}] [:ok n])

(defn ack
  "The acknowledgement's effect: one more."
  [n]
  (swap! acks inc)
  n)

(defn acked [n] [:ok n])

(defn compute [n] [:ok (* 2 n)])

(defn finish [[a b]] [:ok (+ a b)])
