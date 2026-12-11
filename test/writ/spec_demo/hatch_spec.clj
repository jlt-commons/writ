(ns writ.spec-demo.hatch-spec
  "A spec over private fns: ensures, an arity's contract, the state
  graph's steps and its guarded edges, a declared failure, an example,
  a termination measure and the spec's own laws all call them."
  (:require [writ.spec :refer [spec data ann law graph example fails when]]))

(spec {:test false})

(data Hatch (Opened Int) (Shut Int))

(ann clamp [Int Int Int -> Int])
(ann clamp [Int -> Int] {:ensures (fn [x r] (and (<= 0 r) (<= r 9)))})
(ann bump [Int -> Int]
  {:requires (fn [n] (<= (clamp n) limit))
   :ensures  (fn [n r] (<= r 9))})
(ann open-hatch [Shut -> Opened])
(ann close-hatch [Opened -> Shut])
(ann shove [Shut Int -> Shut])
(when shove (fn [h n] (pos? n)))

(data Result (Ok Int) (Zero) (Insufficient))
(ann take-out [Nat Nat -> Result])
(fails take-out :Zero (fn [n amt] (zero? amt)))
(fails take-out :Insufficient (fn [n amt] (< n amt)))

(ann walk-list [(List Int) -> Nat] {:decreases [(count xs)]})

(example bump [3] 4)

(graph {:start [Shut [:Shut 0]], :runs 20})

(law opening-bumps-the-count
  (forall [h Shut] (= (bump (second h)) (second (open-hatch h)))))

(law the-count-stops-at-the-limit
  (forall [x Int] (<= (clamp x) limit)))

(law shoving-moves-it-on
  (forall [h Shut, n Int] (=> (pos? n) (= (+ (second h) n) (second (shove h n))))))

(law walking-counts
  (forall [xs (List Int)] (= (count xs) (walk-list xs))))

(law taking-out-what-is-there-leaves-the-rest
  (forall [n Nat, amt Nat] (=> (and (pos? amt) (<= amt n)) (= [:Ok (- n amt)] (take-out n amt)))))
