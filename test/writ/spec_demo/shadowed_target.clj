(ns writ.spec-demo.shadowed-target
  (:require [writ.spec-demo.shadowed-lib :as lib]))

(defn quadruple [x] (lib/twice (lib/twice x)))
