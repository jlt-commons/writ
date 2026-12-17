(ns writ.spec.wraps
  "The wrappers writ.spec.instrument has put in the target's vars, each with the fn it
  wraps.  A search keyed on the target's code (writ.spec.model-search/code-of) reads
  through them: a check wraps the target anew in each phase, and its code is the same in
  each.")

(def ^:private in-place
  ;; var -> [wrapper fn-it-wraps]
  (atom {}))

(defn noted!
  "Note that wrapper w is in var v's place, wrapping f."
  [v w f]
  (swap! in-place assoc v [w f]))

(defn forgotten!
  "Note that var v holds no wrapper of ours any more."
  [v]
  (swap! in-place dissoc v))

(defn unwrapped
  "The fn wrapper f, in a var's place now, wraps; f when it is no such wrapper."
  [f]
  (or (some (fn [[w g]] (when (identical? w f) g)) (vals @in-place)) f))
