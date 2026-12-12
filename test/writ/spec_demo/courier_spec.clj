(ns writ.spec-demo.courier-spec
  "A graph with events from outside: `await` is a wait step, whose
  outcomes the environment brings (a courier collects the parcel, with
  which courier drawn from a set, or a large parcel is lost), and a
  customer may cancel at `pack` or `await`, before the parcel ships."
  (:require [writ.spec :refer [spec graph on never before]]))

(spec writ.spec-demo.courier
  "Pack an order, wait for a courier, ship it."
  {:in  {:items Int}
   :out {:delivered {:items Int, :courier Keyword, :shipped Bool}
         :refused   Any
         :cancelled Any}})

(graph
  pack  {:packed await, :empty :refused}
  await {:collected ship, :lost :refused}
  ship  {:shipped :delivered})

(on await
  {:collected {:with {courier #{:post :van}}
               :by   (fn [v {:keys [courier]}] (assoc v :courier courier))}
   :lost      {:when (fn [v] (> (:items v) 10))}})

(on [pack await] {:cancel :cancelled})

;; nothing ships without a courier
(never (ship (fn [v] (nil? (:courier v)))))
;; a parcel is collected before it ships
(before :await/collected ship)
