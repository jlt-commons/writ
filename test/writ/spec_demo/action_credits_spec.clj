(ns writ.spec-demo.action-credits-spec
  "actionProperties.qnt's module credits: a credit's owner changes only by an Accept
  of an offer of it, so changeProp holds; Accept checks that the offer's source still
  owns the credit."
  (:require [writ.spec :refer [spec graph on ann refine temporal model-check]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Users offer the credits they own, and accept offers."
  {:out {}})

;; quint's initial state, what the first step takes: owner a map of the credits 1 and 2,
;; and no others
(refine Owners (Closed {1 (Or "a") 2 (Or "b")}))
(refine Start (Closed {:owner Owners}))
(ann init [Start -> Any])

(graph
  init   {:begin system}
  system {:make-offer system, :accept system})

(on init {:begin {}})

(on system {:with {src a/users dst a/users c a/credits}}
  {:make-offer {:when (fn [s {:keys [src dst c]}] (a/can-offer? s src dst c))
                :by (fn [s {:keys [src dst c]}] (a/offer s src dst c))}
   :accept     {:when (fn [s {:keys [src dst c]}] (a/can-accept? s src dst c))
                :by (fn [s {:keys [src dst c]}] (a/accept s src dst c))}})

;; [][\A c \in Credits: ValidChange(c)]_owner
(temporal change-prop
  (always-action (fn [s t] (every? (fn [c] (a/valid-change? s t c)) a/credits)) :keep [:owner]))

;; TLC explores every reachable state; so does the model check, its reachable set the
;; certificate that changeProp holds
(model-check {})
