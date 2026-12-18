(ns writ.spec-demo.algebra-spec
  "Law families: each form states the whole contract its kind of operation
  must meet."
  (:require [writ.spec :refer [spec ann refine graph lawful inverse]]))

(spec writ.spec-demo.algebra {:test false})

(ann by-desc      [Nat Nat -> Int])
(ann same-parity? [Int Int -> Bool])
(ann add-counts   [(Map Keyword Nat) (Map Keyword Nat) -> (Map Keyword Nat)])
(ann normalize [Raw -> Normal])
(ann get-name     [Person -> String])
(ann set-name     [Person String -> Person])
(ann rle-encode   [(Vec Nat) -> (Vec (Tuple Nat Nat))])
(ann rle-decode   [(Vec (Tuple Nat Nat)) -> (Vec Nat)])

;; normalising puts a vector in strictly ascending order
(defn strictly-ascending? [xs] (or (empty? xs) (apply < xs)))

(refine Normal [xs (Vec Nat)] (strictly-ascending? xs))

(refine Raw (Vec Nat))

;; a person is its name and age and no more: put-put compares two maps with =, false of
;; an open record that holds a NaN under another key (writ-c7d.102)
(refine Person (Closed {:name String, :age Nat}))

(graph {:name normalizing})

(lawful by-desc :order)
(lawful same-parity? :equivalence)
(lawful add-counts :monoid {:commutative true})
(lawful normalize :idempotent)
(lawful [get-name set-name] :lens)
(inverse rle-decode rle-encode)
