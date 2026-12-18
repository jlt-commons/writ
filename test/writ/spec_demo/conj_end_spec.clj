(ns writ.spec-demo.conj-end-spec
  "A stack kept in a vector or a list, which = takes for one value, though conj adds to the
  vector's end and to the list's front.  `vec` and `lst` each make the stack [1] from
  none, and `push` conjs 2 onto it, and `clear` starts again: the invariant that 1 stays first breaks only from the
  list.  A search that told states apart by = met the list second, took it for the vector
  already seen, and said the invariant holds (writ-c7d.128)."
  (:require [writ.spec :refer [spec graph on always]]
            [writ.spec-demo.conj-end :as ce]))

(spec writ.spec-demo.conj-end
  "A stack of ones and twos."
  {:in  {:xs :none}
   :out {}})

(graph
  system {:vec system, :lst system, :push system, :clear system})

(on system
  {:vec  {:when (fn [s _] (= :none (:xs s))) :by (fn [s _] (assoc s :xs [1]))}
   :lst  {:when (fn [s _] (= :none (:xs s))) :by (fn [s _] (assoc s :xs (list 1)))}
   :push {:when (fn [s _] (and (coll? (:xs s)) (= 1 (count (:xs s))))) :by ce/push}
   :clear {:when (fn [s _] (and (coll? (:xs s)) (= 2 (count (:xs s))))) :by (fn [s _] (assoc s :xs :none))}})

(always (fn [s] (or (= :none (:xs s)) (= 1 (first (:xs s))))))
