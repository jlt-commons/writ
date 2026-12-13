(ns writ.spec-demo.action-credits-unguarded-spec
  "actionProperties.qnt's module creditsUnguarded: Accept does not check that the
  offer's source still owns the credit, so changeProp fails: a offers credit 1 to b and
  to c, c accepts, and b's stale offer then moves it from c to b."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Users offer the credits they own, and accept offers."
  {:in {:owner {1 (Or "a") 2 (Or "b")}} :out {}})

(graph
  init   {:begin system}
  system {:make-offer system, :accept system})

(on init {:begin {}})

(on system {:with {src a/users dst a/users c a/credits}}
  {:make-offer {:when (fn [s {:keys [src dst c]}] (a/can-offer? s src dst c))
                :by (fn [s {:keys [src dst c]}] (a/offer s src dst c))}
   :accept     {:when (fn [s {:keys [src dst c]}] (a/can-accept-unguarded? s src dst c))
                :by (fn [s {:keys [src dst c]}] (a/accept s src dst c))}})

;; [][\A c \in Credits: ValidChange(c)]_owner
(temporal change-prop-violated
  (always-action (fn [s t] (every? (fn [c] (a/valid-change? s t c)) a/credits)) :keep [:owner]))
