(ns writ.spec-demo.rank-carrier
  "A flag that `finish` should set, which instead leaves Bool: false, then [:x 0], [:x 1],
  ..., never true.")

(defn finishing? [s] (not (true? (:done s))))
(defn finish [s] (assoc s :done (if (false? (:done s)) [:x 0] [:x (inc (second (:done s)))])))
(defn done? [s] (true? (:done s)))
(defn rank [s] (if (false? (:done s)) 1 0))
