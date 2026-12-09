(ns writ.spec-demo.kernel-throws
  "A fn that throws, for the kernel route's throws? laws (writ.lean.clj-model-laws-test). It
   has no spec: writ checks only code that does not throw itself.")

(defn non-neg [n] (if (< n 0) (throw (ex-info "negative" {})) n))
