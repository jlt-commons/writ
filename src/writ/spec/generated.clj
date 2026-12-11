(ns writ.spec.generated
  "The laws writ generates, where the spec's author writes none: the
  deferred termination laws the static check collects from the target's
  source (f:decreases:N, its :requires and :nat companions and a loop's
  f:loop-decreases:N), each signed fn's f:ensures and f:total, and its
  graphs' obligations. A check runs them; writ.bundle/verify makes them
  again, with every other law, through writ.spec.check/law-statements."
  (:require [clojure.string :as str]
            [writ.spec.graph :refer [ensures-laws graph-obligations total-laws]]
            [writ.termination :as termination]))

(defn termination-laws
  "The deferred termination laws of a passing static check of e: one per
  obligation it collected, in its order."
  [e static]
  (mapv #(termination/law % (get (:anns e) (:fn %))) (:decreases-obligations static)))

(defn spec-laws
  "Each signed fn's :ensures law and totality law."
  [e]
  (into (ensures-laws e) (total-laws e)))

(defn graph-laws
  "The obligations of each of the spec's graphs, refs its refinements."
  [e refs]
  (vec (mapcat #(graph-obligations % refs (:invariants e) (:contracts e)) (:graphs e))))

(defn generated-name?
  "Whether law name n is of a form writ gives the generated laws of spec
  entry e: f:total, f:ensures, f:decreases:N, f:requires:N, f:nat:N:i or
  f:loop-decreases:N of a signed fn f, or g:… of one of its graphs g."
  [e n]
  (let [s (str n)
        under (fn [x] (let [p (str x ":")] (when (str/starts-with? s p) (subs s (count p)))))]
    (boolean
      (or (some (fn [f]
                  (when-let [rest (under f)]
                    (re-matches #"total|ensures|(decreases|requires|loop-decreases):\d+|nat:\d+:\d+" rest)))
                (keys (:anns e)))
          (some #(under (first %)) (:graphs e))))))
