(ns writ.spec-demo.split-tally
  "Split a number two ways at once: one branch rounds it down to an even
  number and takes one off, the other counts one up; the total adds the two.  `run`
  waits for both futures.")

(defn start [{:keys [n]}] [:ok n])

(defn prep [n] [:ok n])

(defn even-down [n] [:ok (if (odd? n) (dec n) n)])

(defn less [n] [:ok (dec n)])

(defn count-up [n] [:ok (inc n)])

(defn total [[a b]] [:ok {:low a :high b}])

(defn run [req]
  (let [[_ n] (start req)
        [_ n] (prep n)
        lo (future (let [[_ h] (even-down n)] (less h)))
        hi (future (count-up n))
        [_ a] @lo
        [_ b] @hi
        [_ t] (total [a b])]
    [:done t]))
