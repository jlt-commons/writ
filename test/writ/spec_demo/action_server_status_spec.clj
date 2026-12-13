(ns writ.spec-demo.action-server-status-spec
  "actionProperties.qnt's module serverStatus: Offline, Booting, Online, round again.
  noSkipBoot holds; neverOnlineViolated does not."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A server that boots before it is online."
  {:in {:status (Or :offline)} :out {}})

(graph
  init   {:begin system}
  system {:step system})

(ann system [{:status (Or :offline :booting :online)} -> Any])

(on init {:begin {}})

(on system {:step {:by (fn [s] (a/next-status s))}})

;; [][status = Offline => status' /= Online]_status
(temporal no-skip-boot
  (always-action (fn [s t] (or (not= :offline (:status s)) (not= :online (:status t)))) :keep [:status]))

;; [][status = Booting => status' /= Online]_status
(temporal never-online-violated
  (always-action (fn [s t] (or (not= :booting (:status s)) (not= :online (:status t)))) :keep [:status]))
