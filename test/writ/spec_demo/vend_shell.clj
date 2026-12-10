(ns writ.spec-demo.vend-shell
  "The runner: perform each request the core makes, and feed it the reply."
  (:require [writ.spec-demo.vend :as vend]))

(defn perform! [req]
  (case (first req)
    :Reserve (do (spit (str "/var/stock/" (second req)) (nth req 2)) :ok)
    :Charge (do (slurp (str "https://pay.invalid/" (second req) "/" (nth req 2))) :ok)))

(defn checkout! [sku qty card amount]
  (loop [s (vend/start sku qty card amount)]
    (if (= :Done (first s))
      (second s)
      (recur (vend/step (nth s 2) (perform! (second s)))))))
