(ns writ.spec-demo.loop-recur-macro-lib)

(defmacro again [x] (list 'recur x))
