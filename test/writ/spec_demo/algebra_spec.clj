(ns writ.spec-demo.algebra-spec
  "Law families: each form states the whole contract its kind of operation
  must meet."
  (:require [writ.spec :refer [spec ann refine graph lawful inverse]]))

(spec writ.spec-demo.algebra {:test false})

(ann by-desc      [Nat Nat -> Int])
(ann same-parity? [Int Int -> Bool])
(ann add-counts   [(Map Keyword Nat) (Map Keyword Nat) -> (Map Keyword Nat)])
(ann normalize [Raw -> Normal])
(ann get-name     [{:name String, :age Nat} -> String])
(ann set-name     [{:name String, :age Nat} String -> {:name String, :age Nat}])
(ann rle-encode   [(Vec Nat) -> (Vec (Tuple Nat Nat))])
(ann rle-decode   [(Vec (Tuple Nat Nat)) -> (Vec Nat)])

;; normalising puts a vector in strictly ascending order
(defn strictly-ascending? [xs] (or (empty? xs) (apply < xs)))

(refine Normal [xs (Vec Nat)] (strictly-ascending? xs))

(refine Raw (Vec Nat))

(graph {:name normalizing})

(lawful by-desc :order)
(lawful same-parity? :equivalence)
(lawful add-counts :monoid {:commutative true})
(lawful normalize :idempotent)
(lawful [get-name set-name] :lens)
(inverse rle-decode rle-encode)
