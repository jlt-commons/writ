(ns writ.spec-demo.kernel-strings
  "Plain Clojure that asks whether a string is empty, which the kernel route models for every
  string, and counts one, which it models only in the Basic Multilingual Plane
  (writ.lean.clj-model-seq-strings-test).")

(defn present? [s] (if (seq s) true false))

(defn blank-str? [s] (empty? s))

(defn token-or-nil [s] (when (seq s) s))

(defn len [s] (count s))
