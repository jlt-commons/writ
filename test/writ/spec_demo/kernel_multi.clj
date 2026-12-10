(ns writ.spec-demo.kernel-multi
  "Multimethods for the kernel route: one closed in its namespace, with a
  default, and one a test adds a method to from outside.")

(defmulti kind first)
(defmethod kind :a [_] 1)
(defmethod kind :default [_] 0)

(defmulti opened first)
(defmethod opened :a [_] 1)
