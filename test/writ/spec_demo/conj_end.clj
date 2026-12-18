(ns writ.spec-demo.conj-end
  "A stack of ones and twos, kept in a vector or a list (writ.spec-demo.conj-end-spec).")

(defn push [s _] (update s :xs conj 2))
