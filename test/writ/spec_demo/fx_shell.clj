(ns writ.spec-demo.fx-shell
  "A shell over the pipeline whose fns do different effects."
  (:require [writ.spec-demo.pipeline :as p]))

(def hits (atom 0))

(defn- show [r] (println (pr-str r)) r)

(defn serve [line]
  (show (p/handle line)))

(defn serve-counted [line]
  (swap! hits inc)
  (serve line))

(defn stamp [line]
  [(System/currentTimeMillis) (p/handle line)])

(defn pick [lines]
  (p/handle (rand-nth lines)))

(defn quiet [line]
  (p/handle line))
