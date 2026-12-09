(ns writ.spec-demo.kernel-throws
  "A fn that throws, for the kernel route's throws? laws (writ.lean.clj-model-laws-test). It
   has no spec: writ checks only code that does not throw itself.")

(defn non-neg [n] (if (< n 0) (throw (ex-info "negative" {})) n))

(defn all-non-neg [xs] (mapv non-neg xs))

(defn countdown [n] (cond (< n 0) (throw (ex-info "negative" {})) (zero? n) :done :else (countdown (dec n))))

(defn check-all [xs] (if (seq xs) (if (neg? (first xs)) (throw (ex-info "negative" {})) (check-all (next xs))) :ok))
