(ns writ.spec-demo.quint-token-env-spec
  "Quint's token.qnt driven by its environment: neverStopped is true but not inductive,
  and the strengthening it needs, that some node holds the token, is existential, so a
  search for a universal one finds none (token_updr.out)."
  (:require [writ.spec :refer [spec graph vars on invariant ann refine]]
            [writ.spec-demo.quint-token-env :as t]))

(spec writ.spec-demo.quint-token-env
  "A token passes between nodes."
  {:in {:nodes Nodes} :out {}})

(refine Node (Or :n1 :n2 :n3))
;; assume someNode = nodes.exists(n => n == n)
(refine Nodes [ns (Set Node)] (not (empty? ns)))

(graph
  start  {:ready system}
  system {:pass system, :finish system})

(ann system [{:nodes Nodes} -> Any])

(vars {holders (Set Node), stopped Bool})

(on system {:with {n (fn [s _] (:nodes s)), m (fn [s _] (:nodes s))}}
  {:pass {:when (fn [_ {:keys [n]}] (t/can-pass? n)) :by (fn [s {:keys [n m]}] (t/pass s n m))}
   :finish {:when (fn [s _] (t/can-finish? (:nodes s))) :by (fn [s _] (t/finish s))}})

;; val neverStopped = not(stopped)
(invariant never-stopped (fn [s v] (not (:stopped v))))
