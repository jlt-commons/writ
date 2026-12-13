(ns writ.spec-demo.action-lock-spec
  "actionProperties.qnt's module lock with step: a thread takes the lock only when it
  is free, so lockRelease holds."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "Threads take and release a lock."
  {:in {:lock (Or :none)} :out {}})

(graph
  init   {:begin system}
  system {:acquire system, :release system})

(ann system [{:lock (Or :none "t1" "t2")} -> Any])

(on init {:begin {}})

(on system {:with {t a/threads}}
  {:acquire {:when (fn [s _] (a/free? s)) :by (fn [s {:keys [t]}] (a/acquire s t))}
   :release {:when (fn [s _] (not (a/free? s))) :by (fn [s _] (a/release s))}})

;; [][lock /= NULL => lock' \in {lock, NULL}]_lock
(temporal lock-release
  (always-action (fn [s t] (or (= :none (:lock s)) (contains? #{(:lock s) :none} (:lock t)))) :keep [:lock]))
