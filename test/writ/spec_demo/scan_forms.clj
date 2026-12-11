(ns writ.spec-demo.scan-forms
  "A namespace with a macro, a form no spec covers.")

(defmacro twice [x] (list 'do x x))

(defn classify [n]
  (if (pos? n) :data :idle))
