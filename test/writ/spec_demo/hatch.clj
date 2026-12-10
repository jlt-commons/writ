(ns writ.spec-demo.hatch
  "A hatch whose steps and helpers are all private: its spec names them
  as the code does, and the code keeps them private.")

(def ^:private limit 9)

(defn- clamp
  ([x] (clamp x 0 limit))
  ([x lo hi] (max lo (min hi x))))

(defn- bump [n] (clamp (inc n)))

(defn- open-hatch [h]
  (case (first h)
    :Shut [:Opened (bump (second h))]
    h))

(defn- close-hatch [h]
  (case (first h)
    :Opened [:Shut (second h)]
    h))

(defn- shove
  "A shut hatch pushed by n; only a push forward moves it."
  [h n]
  (case (first h)
    :Shut (if (pos? n) [:Shut (+ (second h) n)] h)
    h))

(defn- take-out [n amt]
  (cond (zero? amt) [:Zero]
        (< n amt) [:Insufficient]
        :else [:Ok (- n amt)]))

(defn- walk-list [xs]
  (if (seq xs) (inc (walk-list (rest xs))) 0))
