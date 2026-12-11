(ns writ.spec-demo.loop-arms-let
  "A recur under a `let` inside each arm, one of them shadowing the loop's
  own binding.")

(defn drain [n]
  (loop [i n k 0]
    (if (pos? i)
      (if (>= i 3)
        (let [i (- i 3)
              k (+ k 3)]
          (recur i k))
        (let [j (dec i)]
          (recur j (inc k))))
      k)))
