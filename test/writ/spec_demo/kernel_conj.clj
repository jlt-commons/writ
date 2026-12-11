(ns writ.spec-demo.kernel-conj
  "Plain Clojure a law tests through and, or, when, cond and not with seq on a
  string (writ.lean.clj-model-seq-conj-test).")

(defn validate-session [session]
  (if (seq (:token session))
    [:authorized session]
    [:unauthorized {:error :unauthorized}]))

(defn both? [a b]
  (if (seq a) (if (seq b) true false) false))
