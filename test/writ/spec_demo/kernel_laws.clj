(ns writ.spec-demo.kernel-laws
  "Plain Clojure the kernel route for laws is tested on (writ.lean.clj-model-laws-test).")

(defn add [a b] (+ a b))

(defn- twice [x] (add x x))

(defn double-all [xs] (map twice xs))

(defn total [xs] (reduce + 0 xs))

(defn label [{:keys [name n]}] (str name ":" n))

(defn shape-area [s]
  (case (first s)
    :circle (let [[_ r] s] (* 3 r r))
    :rect (let [[_ a b] s] (* a b))))

(defn clamp [x lo hi] (cond (< x lo) lo (> x hi) hi :else x))

(defn bump
  "n stepped up when on, else kept: a law over it mixes a Bool and an Int."
  [on n] (if on (inc n) n))

(defn tally
  "The visits of the stages that are on, over a count of them (quint's lock's `entered`)."
  [a b va vb] (count (filter pos? [(if a va 0) (if b vb 0)])))
