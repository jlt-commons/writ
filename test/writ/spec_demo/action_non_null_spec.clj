(ns writ.spec-demo.action-non-null-spec
  "actionProperties.qnt's module nonNull: the value goes from None to 0 and up to 3,
  then stays.  staysNonNull holds; frozenOnceSetViolated does not.  At 3 quint's step
  leaves it as it is; writ's run ends there by :halt."
  (:require [writ.spec :refer [spec graph on ann fair temporal]]
            [writ.spec-demo.action-props :as a]))

(spec writ.spec-demo.action-props
  "A value that, once set, is never unset."
  {:in {:value (Or :none)} :out {:done Any}})

(graph
  init   {:begin system}
  system {:step system, :halt :done})

(ann system [{:value (Or :none Int)} -> Any])

(on init {:begin {}})

(on system
  {:step {:when (fn [s] (a/counting? s)) :by (fn [s] (a/count-up s))}
   :halt {:when (fn [s] (a/at-3? s))}})

;; [][val /= NULL => val' /= NULL]_val
(temporal stays-non-null (always-action (fn [s t] (or (= :none (:value s)) (not= :none (:value t)))) :keep [:value]))

;; [][val /= NULL => UNCHANGED val]_val
(temporal frozen-once-set-violated (always-action (fn [s t] (or (= :none (:value s)) (= (:value t) (:value s)))) :keep [:value]))
