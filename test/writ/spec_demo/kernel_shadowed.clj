(ns writ.spec-demo.kernel-shadowed
  "Fns whose definition is not the last top-level defn of their name in this file:
  the kernel route must not model them from it.")

(defn twice [x] (+ x x))

;; a definition the reader does not see at the top level
(when true
  (defn twice [x] (* 3 x)))

(defn bump [x] (+ x 1))

;; the same name, defined in another namespace
(in-ns 'writ.spec-demo.kernel-shadowed-other)
(clojure.core/refer 'clojure.core)
(defn bump [x] (- x 1))
(in-ns 'writ.spec-demo.kernel-shadowed)

(defn plain [x] (+ x 7))

(defn redeclared [x] (+ x 9))
(declare redeclared)

(def state (atom {::mode :idle}))

(defmulti kind first)
(defmethod kind :a [_] 1)
(defmethod kind :default [_] 0)

(defrecord Pair [l r])
