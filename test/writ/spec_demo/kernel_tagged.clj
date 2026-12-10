(ns writ.spec-demo.kernel-tagged
  "Tagged vectors through the kernel route (writ.lean.clj-model-laws-test): a fn returns
  [outcome value] and its caller reads the value back.")

(defn mk [x] [:ok {:a x}])

(defn by-nth [x] (:a (nth (mk x) 1)))

(defn by-first [x] (first (mk x)))

(defn by-destructure [x] (let [[o v] (mk x)] [o (:a v)]))

(def ^:private taken #{1 2})

(defn hold [x] (if (contains? taken x) [:taken {:seat x}] [:held {:seat x}]))
