(ns writ.spec-demo.kernel-consts
  "Plain Clojure that reads constants, which the kernel route for laws
  models (writ.lean.clj-model-laws-test).")

(def ^:private rates {:a 1 :b 2})

(def ^:private open-days #{1 2 3})

(def ^:private computed (into {} [[:a 1]]))

(def ^:private lookup (fn [m k] (get m k 0)))

(defn rate [k] (get rates k 0))

(defn open? [d] (contains? open-days d))

(defn via-computed [k] (get computed k 0))

(defn via-fn [k] (lookup computed k))

(defn twice-rate [k] (* 2 (rate k)))
