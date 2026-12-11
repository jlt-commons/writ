(ns writ.spec.recorded-vars
  "Replaying a recorded step of a behaviour spec that declares `vars`.
  Updating a declared var is not an effect a replay must skip: the run
  records the vars' values at each step (writ.run), so the step is called
  again with them set as they were when it was entered, and what it
  leaves in the vars it updates is held to what the run recorded."
  (:require [writ.lean.clj-model.state :as st]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.vars :as vars]))

(defn effects-of
  "What fn q of e does beyond the declared vars (bvars/other-effects)."
  [e q]
  (bvars/other-effects e q))

(defn unmodelled
  "Why step of e cannot be replayed for what it does to the vars: writ
  cannot read it (step-effects' :unread), or a var it touches is not a
  cell of its own (a validator, a watch, an alias, a reference inside its
  value: setting the vars and replaying would not be the run); else nil."
  [e step]
  (let [fx (get (bvars/step-effects e) step)
        [v why] (when (not= :pure (:mode fx :pure)) (first (st/independence-problems (vars/refs-of e))))]
    (cond v (str "the spec's var `" (name (symbol v)) "` is not a cell of its own (" why ")")
          (:unread fx) (str "`" step "` touches the spec's vars in a way writ does not model (" (:unread fx) ")"))))

(defn vars-at
  "The values of e's vars a run recorded at position p, each under its
  name as a symbol key of the state (writ.trace), as the laws read them
  ({:cash 100}); nil when it recorded not all of them."
  [e p]
  (let [names (map first (bvars/declared e))]
    (when (and (seq names) (every? #(contains? p %) names))
      (into {} (for [n names] [(keyword (name n)) (get p n)])))))

(defn- touches? [fx step] (not= :pure (:mode (get fx step) :pure)))

(defn unkept
  "Why the run did not keep the vars step reads or updates, at its entry
  position ep or its outcome position p, else nil; fx is step-effects."
  [e fx step ep p]
  (when (and (touches? fx step) (not (and (vars-at e ep) (vars-at e p))))
    (str "the run did not keep the values of the spec's vars `" step "` touches")))

(defn replayed
  "[now differs]: now what (f), the replay of step, gives with e's vars set
  to the values the run recorded at its entry position ep; differs, when
  it leaves a var it updates otherwise than the run recorded at its
  outcome position p, how, else nil.  The vars are put back after.  fx is
  step-effects."
  [e fx step ep p f]
  (let [vs (vars/refs-of e)]
    (if-not (touches? fx step)
      [(f) nil]
      (vars/with-vars*
        (mapv (fn [v] [v (get (vars-at e ep) (keyword (name (symbol v))))]) vs)
        (fn []
          (let [now (f)
                ks (map keyword (keys (:updates (get fx step))))
                left (select-keys (vars/values-of vs) ks)
                want (select-keys (vars-at e p) ks)]
            [now (when (not= want left)
                   (str "leaves the vars at " (pr-str left) ", not " (pr-str want)))]))))))
