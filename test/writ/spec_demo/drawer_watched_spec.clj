(ns writ.spec-demo.drawer-watched-spec
  "A frame drawer-watched breaks: bump swaps only cash in its code, but
  cash's watch changes spare as well.  Its vars are refused."
  (:require [writ.spec :refer [spec graph vars ensures]]))

(spec writ.spec-demo.drawer-watched {:in {:n Int} :out {:done Any}})

(graph
  bump {:ok :done})

(vars {cash Nat, spare Nat, plain Nat, till Nat, box Any})

;; false in Jolt: the watch sets spare to cash's new value
(ensures bump (fn [s s' v v'] (= (:spare v') (:spare v))))
