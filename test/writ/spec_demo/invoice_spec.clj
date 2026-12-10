(ns writ.spec-demo.invoice-spec
  "A behaviour spec whose outcomes are states: a refinement names the
  result it takes."
  (:require [writ.spec :refer [spec graph refine]]))

(spec writ.spec-demo.invoice
  "Close a paid invoice, chase one still owed."
  {:in  {:amount Nat, :paid Nat}
   :out {:closed {:receipt Nat}
         :chased {:reminder Nat}}})

(graph
  settle  {Paid receipt, Due remind}
  receipt {:sent :closed}
  remind  {:sent :chased})

(refine Paid [i {:status Keyword, :amount Nat}] (= :paid (:status i)))
(refine Due [i {:status Keyword, :amount Nat, :owed Nat}] (= :due (:status i)))
