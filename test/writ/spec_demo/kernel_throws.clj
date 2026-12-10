(ns writ.spec-demo.kernel-throws
  "A fn that throws, for the kernel route's throws? laws (writ.lean.clj-model-laws-test). It
   has no spec: writ checks only code that does not throw itself.")

(defn throws?
  "The target's own fn that happens to be named throws?: not writ's."
  [n] (= n 7))

(defn non-neg [n] (if (< n 0) (throw (ex-info "negative" {})) n))

(defn all-non-neg [xs] (mapv non-neg xs))

(defn countdown [n] (cond (< n 0) (throw (ex-info "negative" {})) (zero? n) :done :else (countdown (dec n))))

(defn check-all [xs] (if (seq xs) (if (neg? (first xs)) (throw (ex-info "negative" {})) (check-all (next xs))) :ok))

(defmacro rebind-then
  "`x` bound to an unused name (a lazy seq there is never realised), `v` rebound to `val`, then
   `x` again as the value: the same form object in a non-tail and a tail position."
  [v val x]
  `(let [unused# ~x ~v ~val] ~x))
