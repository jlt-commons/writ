(ns writ.lean.nat-int-conformance-test
  "Direct translations of Ansatz's test/lean/nat_int_conformance.lean.
  Uses list-conformance-test translation rules; explicit type arguments spell Lean @ applications.
  Constructor branches use the kernel's field names. No alternative proof scripts for gaps.
  Ansatz's equation-generation regression tests in the same file test the elaborator, not the
  Lean scripts, and are left out here.

  Ported from Ansatz's test/ansatz/nat_int_conformance_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest]]
            [writ.lean.conformance-support :as cs]))

;; Lean reference: src/Lean/Elab/Tactic/{Induction,Simp,Decide}.lean,
;; evalInductionCore/evalCasesCore, evalSimp, evalDecideCore.
;; Surface if uses Bool.rec/Nat.ble for Lean's propositional comparison.
;; Int.ofNat spells the typed zero in the match base case explicitly.
;; Lean 4.33 rejects deprecated simp_arith; n19 uses Lean simp +arith.
(def ^:private defs
  '[(writ.lean.core/defn tally [xs :- (List Nat)] Nat (match xs nil 0 (cons h t) (+ (tally t) 1)))
    (writ.lean.core/defn total [xs :- (List Nat)] Nat (match xs nil 0 (cons h t) (+ h (total t))))
    (writ.lean.core/defn zeros [n :- Nat] Nat (match n zero 0 (succ k) (+ (zeros k) 0)))
    (writ.lean.core/defn power [a :- Nat, n :- Nat] Nat (match n zero 1 (succ k) (* (power a k) a)))
    (writ.lean.core/defn factorial [n :- Nat] Nat (match n zero 1 (succ k) (* (+ k 1) (factorial k))))
    (writ.lean.core/defn peak [xs :- (List Nat)] Nat (match xs nil 0 (cons h t) (if (Nat.ble h (peak t)) (peak t) h)))
    (writ.lean.core/defn itotal [xs :- (List Int)] Int (match xs nil (Int.ofNat 0) (cons h t) (+ h (itotal t))))])

(def ^:private theorems
  '[[n01_zeros [n :- Nat]
     (= (zeros n) 0)
     [(and_then (induction n) (simp [zeros *]))]]
    [n02_tally_nonneg [xs :- (List Nat)]
     (<= Nat 0 (tally xs))
     [(omega)]]
    [n03_tally_cons [x :- Nat, xs :- (List Nat)]
     (> (tally (List.cons Nat x xs)) (tally xs))
     [(simp [tally])]]
    [n04_total_cons [x :- Nat, xs :- (List Nat)]
     (<= (total xs) (total (List.cons Nat x xs)))
     [(and_then (simp [total]) (omega))]]
    [n05_total_zero [xs :- (List Nat), h :- (= (total xs) 0), x :- Nat]
     (= (total (List.cons Nat x xs)) x)
     [(simp [total h])]]
    [n06_sub_self [xs :- (List Nat)]
     (= (- (total xs) (total xs)) 0)
     [(omega)]]
    [n07_sub_truncate [xs :- (List Nat), n :- Nat, h :- (<= (total xs) n)]
     (= (- (total xs) n) 0)
     [(omega)]]
    [n08_sub_cancel [xs :- (List Nat), n :- Nat]
     (= (- (+ (total xs) n) n) (total xs))
     [(omega)]]
    [n09_le_trans [xs :- (List Nat), a :- Nat, b :- Nat, h :- (<= (total xs) a), k :- (<= a b)]
     (<= (total xs) b)
     [(exact (Nat.le_trans h k))]]
    [n10_peak_head [x :- Nat, xs :- (List Nat)]
     (<= x (peak (List.cons Nat x xs)))
     [(simp only [peak]) (and_then (split) (omega))]]
    [n11_peak_tail [x :- Nat, xs :- (List Nat)]
     (<= (peak xs) (peak (List.cons Nat x xs)))
     [(simp only [peak]) (and_then (split) (omega))]]
    [n12_power_one [n :- Nat]
     (= (power 1 n) 1)
     [(and_then (induction n) (simp [power *]))]]
    [n13_power_zero [a :- Nat]
     (= (power a 0) 1)
     [(rfl)]]
    [n14_factorial_four []
     (= (factorial 4) 24)
     [(decide)]]
    [n15_power_closed []
     (= (power 2 5) 32)
     [(decide)]]
    [n16_itotal_cons [x :- Int, xs :- (List Int)]
     (= Int (- (itotal (List.cons Int x xs)) x) (itotal xs))
     [(and_then (simp [itotal]) (omega))]]
    [n17_int_cancel [xs :- (List Int), n :- Int]
     (= Int (- (+ (itotal xs) n) n) (itotal xs))
     [(omega)]]
    [n18_int_bound [xs :- (List Int), n :- Int, h :- (<= (itotal xs) n)]
     (<= Int (- (itotal xs) n) 0)
     [(omega)]]
    [n19_simp_arith [xs :- (List Nat)]
     (Not (= (+ (total xs) 1) 0))
     [(simp +arith)]]
    [n20_total_closed []
     (And (= (total (List.cons Nat 2 (List.cons Nat 3 (List.cons Nat 4 (List.nil Nat))))) 9) (= Nat (- 3 5) 0))
     [(decide)]]])

(def ^:private known-gaps
  {'n19_simp_arith "simp +arith: arithmetic simprocs are not ported; omega is a solver, not a simp normalizer."})

(deftest nat-int-conformance
  (cs/check-suite "nat/int"
                  (cs/run-suite 'writ.lean.nat-int-conformance-test defs theorems)
                  known-gaps))
