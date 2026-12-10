(ns writ.spec-demo.vend-shell-bad
  "A runner that does more than connect: it logs each step, and never
  asks step about a reply."
  (:require [writ.spec-demo.vend :as vend]))

(defn perform! [req]
  (case (first req)
    :Reserve (do (spit (str "/var/stock/" (second req)) (nth req 2)) :ok)
    :Charge (do (slurp (str "https://pay.invalid/" (second req) "/" (nth req 2))) :ok)))

(defn checkout! [sku qty card amount]
  (let [s (vend/start sku qty card amount)]
    (println "starting" s)
    (perform! (second s))
    [:Paid amount]))
