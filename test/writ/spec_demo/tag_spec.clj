(ns writ.spec-demo.tag-spec
  "Contracts whose own names are those of core fns and target fns: each
  name means what the contract's fn binds it to."
  (:require [writ.spec :refer [spec ann graph law refine]]))

(spec writ.spec-demo.tag)

(ann label [K -> S]
  {:ensures (fn [k r] (= k (keyword r)))})
(ann total [Items -> N])
(ann add-item [Items Nat -> Items]
  {:ensures (fn [items x total] (= (count total) (inc (count items))))})

(refine Items (List Nat))
(refine K Keyword)
(refine N Nat)
(refine S String)

(graph {:name tagging})

(law total-counts (forall [xs (List Nat)] (= (count xs) (total xs))))
(law added-last (forall [xs (List Nat), x Nat] (= x (last (add-item xs x)))))
