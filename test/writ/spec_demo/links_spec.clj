(ns writ.spec-demo.links-spec
  "The store goes around a loop: `add` returns the store with a code, and
  the store is taken back out of that result for the next add."
  (:require [writ.spec :refer [spec ann law graph refine]]))

(spec writ.spec-demo.links)

(ann add [Links String -> Added])

(refine Added (Tuple (Map String String) String))
(refine Links (Map String String))

(graph {:name store, :start [Links {}]})

(law add-keeps-the-url
  (forall [links (Map String String), url String]
    (let [[links2 code] (add links url)] (= url (get links2 code)))))

(law add-grows-the-store-by-one
  (forall [links (Map String String), url String]
    (=> (not (contains? links (str (count links))))
        (= (inc (count links)) (count (first (add links url)))))))
