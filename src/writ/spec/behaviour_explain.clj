(ns writ.spec.behaviour-explain
  "What a behaviour spec's step laws say when they fail, in the voice of
  the spec's own laws."
  (:require [clojure.string :as str]))

(defn guard-clauses
  "The clauses of guard p's test, (fn [..] (and a b ..)), two or more;
  nil for any other guard."
  [p]
  (when (and (seq? p) (= 'fn (first p)) (= 3 (count p)))
    (let [body (nth p 2)]
      (when (and (seq? body) (= 'and (first body)) (< 2 (count body)))
        (vec (rest body))))))

(defn step-law-explain
  "What a step law's failure says, in the voice of the step's own laws."
  [{:keys [kind outcome pred preds] :as it} step]
  (let [show #(pr-str (if (seq? %) (nth % 2) %))
        on (if outcome (str " and gives " outcome) "")]
    (case kind
      :ensures (str "every input that reaches " step on " must meet its ensures, " (show pred)
                    (when (seq? pred)
                      (let [[a b] (second pred)] (str ", where " a " is its input and " b " what it passes on"))))
      :when (str step " may give " outcome " only when " (show pred)
                 " holds, but an input that reaches it gives it while the guard is false")
      :changes (let [[vs ks] ((juxt filter remove) symbol? pred)]
                 (str (if outcome (str "when it gives " outcome ", ") "") step " may change only "
                      (if (seq ks) (str/join ", " (map pr-str ks)) "nothing") " of the map it is given"
                      (when (seq vs) (str " and update only " (str/join ", " vs) " of the spec's vars"))
                      ", and must pass on everything else as it was"))
      :at (str "every value that reaches " step " must meet " (str/join " and " (map show preds)))
      :when-clause (str "clause " (pr-str (nth (guard-clauses pred) (:clause it))) " of the guard of " step
                        " for " outcome " never fails on its own: over every input that reaches " step
                        ", whenever the other clauses hold, so does it, and it rules out nothing they do not")
      :out (str "what " step " passes on with " outcome " ends the run in " (:to it) ", so it must have the shape "
                (if (:derived it) "writ infers for " "the spec's :out gives ") (:to it) ", " (pr-str pred)))))
