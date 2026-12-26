(ns writ.spec-demo.string-records
  "Two accounts keyed by their owners' names, a closed record of string keys, as quint's
  ports keep a map over a set of strings: a coin moves from one owner to the other.")

(def owners #{"alice" "bob"})

(defn other [p] (if (= p "alice") "bob" "alice"))

(defn give
  "p gives the other one coin, when p has one."
  [s p]
  (when (pos? (get s p))
    (-> s (update p dec) (update (other p) inc))))

(defn total [s] (+ (get s "alice") (get s "bob")))

(defn- init
  [_]
  [:ready {"alice" 2 "bob" 0}])
