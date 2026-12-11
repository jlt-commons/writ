(ns writ.spec-demo.bank-overlap-spec
  "A step with two cases, each under its own guard: a withdrawal the
  balance covers pays out and changes only the balance; one it does not
  overdraws the account and changes only the status and the fee. The
  cases must not overlap: here they do, at a withdrawal of exactly the
  balance."
  (:require [writ.spec :refer [spec ann refine graph when changes]]))

(spec writ.spec-demo.bank {:test false})

(refine Status [s Keyword] (contains? #{:open :overdrawn} s))
(refine Account [a {:status Status, :balance Nat, :fee Nat}] true)
(refine Open [a Account] (and (= :open (:status a)) (zero? (:fee a))))
(refine Overdrawn [a Account] (and (= :overdrawn (:status a)) (pos? (:fee a))))

(ann withdraw [Open Nat -> (Or Open Overdrawn)])
(when withdraw {Open covered?, Overdrawn short?})
(changes withdraw {Open [:balance], Overdrawn [:status :fee]})

(defn covered? [a amt] (<= amt (:balance a)))
(defn short? [a amt] (<= (:balance a) amt))

(graph {:final [Overdrawn]})
