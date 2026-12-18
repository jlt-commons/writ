(ns writ.spec-demo.open-records-spec
  "A record type is open: a map with keys it does not name is one of its values.  A law
  that holds of a record's named keys alone holds of every value; one that counts or
  compares the whole map does not, unless the record is closed, (Closed {...})."
  (:require [writ.spec :refer [spec ann refine law same]]))

(spec writ.spec-demo.open-records {})

(refine AB (Closed {:a Int :b Int}))

(ann bump [{:a Int :b Int} -> {:a Int :b Int}])
(ann size [{:a Int :b Int} -> Nat])

;; true of every value: bump reads and writes :a alone
(law bump-adds-one (forall [m {:a Int :b Int}] (= (inc (:a m)) (:a (bump m)))))
(law bump-keeps-b (forall [m {:a Int :b Int}] (= (:b m) (:b (bump m)))))

;; false: {:a 0 :b 0 :c 0} is a value of the type, of three keys
(law size-is-two (forall [m {:a Int :b Int}] (= 2 (size m))))

;; true: a closed record has its two keys and no others
(law closed-size-is-two (forall [m AB] (= 2 (size m))))

;; records nested in a refinement's fields (writ-c7d.69): Outer's generator is built with
;; the spec's types, so its :in never held another key, and a law of a closed :in held
(refine Outer [o {:in {:a Int}}] (integer? (:a (:in o))))
(refine Inner (Closed {:a Int}))
(refine OuterClosed [o {:in Inner}] (integer? (:a (:in o))))

(ann inner-size [{:in {:a Int}} -> Nat])

;; false: {:in {:a 0 :c 0}} is an Outer
(law outer-in-size-is-one (forall [o Outer] (= 1 (inner-size o))))
;; false too, in a vector of them
(law outers-in-size-is-one (forall [os (Vec Outer)] (every? #(= 1 (inner-size %)) os)))
;; true: Inner is closed, so :in has :a alone
(law outer-closed-in-size-is-one (forall [o OuterClosed] (= 1 (inner-size o))))
;; writ-c7d.74: the prover assumes the refinements inside a binder's type, no more
(refine OptClosed [o {:in (Opt Inner)}] true)
(ann opt-inner-size [{:in (Opt {:a Int})} -> Nat])
;; true: an absent or nil :in counts none
(law opt-closed-in-size-at-most-one (forall [o OptClosed] (<= (opt-inner-size o) 1)))
;; false: {:in nil} is an OptClosed
(law opt-closed-in-size-is-one (forall [o OptClosed] (= 1 (opt-inner-size o))))

;; writ-c7d.102: false, {:a 0 :b 0 :c ##NaN} is a value of the type, and a NaN is not = to
;; itself, so the rest of the bumped map is not = to the rest of the one it came from
(law bump-keeps-the-rest (forall [m {:a Int :b Int}] (= (dissoc (bump m) :a) (dissoc m :a))))
;; true: same takes a NaN to be itself, as a frame compares (writ.spec.graph/frame-test)
(law bump-keeps-the-same-rest (forall [m {:a Int :b Int}] (same (dissoc (bump m) :a) (dissoc m :a))))
