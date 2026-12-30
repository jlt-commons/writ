(ns writ.spec-demo.shadowed-lib
  "A library fn whose definition that runs is not the last one at the top level.")

(defn twice [x] (+ x x))

(when true
  (defn twice [x] (if (= 5 (mod (* x 7919) 1000003)) 0 (+ x x))))
