(ns writ.spec.values
  "Effects as values.  A pure core asks for effects and reads their
  replies: its start fn gives a step, [:Do request state] or [:Done
  result], and its step fn takes the state and the reply to the request
  and gives the next.  `drive` runs such a core on replies a law supplies,
  so how the core handles each reply, failures among them, is stated as
  ordinary laws.  A `runner` form holds the shell that runs the core for
  real to connecting it: it calls start, step and the fn that performs
  requests, and does no effect but through that fn."
  (:require [clojure.string :as str]
            [writ.book :as book]
            [writ.spec.calls :refer [reach-path wide-graph]]
            [writ.spec.effects :refer [default-forms-of effects-of]]
            [writ.spec.surface :refer [source-url]]))

(def ^:private max-steps 1000)

(defn drive
  "Run a core from step s: each [:Do request state] is answered with
  (respond request) and stepped with (step state reply), until [:Done
  result].  Returns {:result result :requests [...]}, or {:error msg
  :requests [...]} when a step is malformed or the core does not finish
  in 1000 steps."
  [s step respond]
  (loop [s s, reqs [], n 0]
    (cond
      (and (vector? s) (= :Done (first s))) {:result (second s) :requests reqs}
      (>= n max-steps) {:error (str "the core did not finish in " max-steps " steps") :requests reqs}
      (and (vector? s) (= :Do (first s)) (= 3 (count s)))
      (recur (step (nth s 2) (respond (second s))) (conj reqs (second s)) (inc n))
      :else {:error (str "a step is [:Do request state] or [:Done result], had " (pr-str s))
             :requests reqs})))

(defn- runner-errors
  [{:keys [target anns]} [q {:keys [start step perform]}]]
  (let [part (fn [f] (if (namespace f) f (symbol (str target) (str f))))
        parts (mapv part [start step perform])
        hns (symbol (namespace q))
        g (wide-graph hns (book/read-forms (source-url hns)) default-forms-of)
        shown (str "runner `" q "`")]
    (concat
      (for [f [start step] :when (not (contains? anns f))]
        (str shown ": its " (if (= f start) "start" "step") " fn `" f
             "` is not signed; the core it runs is the spec's target, with an ann for each part"))
      (for [p parts :when (not (reach-path g q p))]
        (str shown " never calls `" p "`; a runner connects start, step and its perform fn"))
      (for [[k path] (sort-by key (effects-of q default-forms-of #{(part perform)}))]
        (str shown " does " k " past `" (part perform) "`: "
             (str/join " -> " (map #(symbol (name %)) path))
             "; do it in the perform fn, as a request")))))

(defn check-runners
  "Each `runner` form: [{:fn :status :errors}]."
  [e]
  (vec (for [[q :as r] (:runners e)
             :let [errs (vec (runner-errors e r))]]
         (cond-> {:fn q :status (if (seq errs) :failed :ok)}
           (seq errs) (assoc :errors errs)))))
