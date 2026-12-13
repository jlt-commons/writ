(ns writ.spec-demo.action-client-queue-impatient-spec
  "actionProperties.qnt's module clientQueue with --step=impatientStep: the client
  may switch at any time, so stickyClient fails."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Serve a client's queue before switching to another."
  {:in {:curr (Or "c1") :queue {"c1" (Or 2) "c2" (Or 2)}} :out {}})

(graph
  init   {:begin system}
  system {:step system})

(ann system [{:curr (Or "c1" "c2") :queue {"c1" Int "c2" Int}} -> Any])

(on init {:begin {}})

(on system {:with {c a/clients}}
  {:step {:by (fn [s {:keys [c]}] (a/impatient-step s c))}})

;; [][queue[curr] /= <<>> => UNCHANGED curr]_<<curr, queue>>
(temporal sticky-client
  (always-action (fn [s t] (or (a/queue-empty? s (:curr s)) (= (:curr t) (:curr s)))) :keep [:curr :queue]))
