(ns writ.spec-demo.kernel-unreadable
  "A namespace whose source the kernel route cannot read in full: it loads, but the `#=` form
   is refused by a reader with *read-eval* false, as the route reads sources
   (writ.lean.clj-model-laws-test).")

(defn before [n] (+ n 1))

(def answer #=(+ 40 2))

(defn after [n] (+ n 2))
