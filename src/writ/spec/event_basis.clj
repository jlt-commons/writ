(ns writ.spec.event-basis
  "The routing basis of a spec the environment drives: one with `on` events and no code
  that routes its steps (no :entry, and no fn of the target that calls a step).

  A proof about such a spec (an inductive invariant, a model check's certificate, a rank)
  is a proof about the spec's model of an environment-driven system: the graph is the
  routing, as a TLA+ spec's Next is, and the environment, not code, picks which event
  fires.  There is no code routing to refine, so the routing laws an :entry needs
  (#route, #cases) have nothing to say.  What the proof rests on instead:

    (a) the events' guards and effects (`:when`, `:by`, the sets `:with` draws from):
        they are code, and the obligations run them, so each obligation over an event
        must be proved, as any other; and they must be functions of the state, with no
        effect of their own (writ.spec.effects), since the model takes them to be;
    (b) every code step, at the start or where an event leads, giving only its declared
        outcomes and passing what its edges say: its step law (g:step, #same, #passes)
        proved, as for an :entry's routing;
    (c) nothing outside the steps and events changing the spec's vars: with no driver
        no code outside the steps and events runs.  An event's guard and effect may read
        the declared vars and its effect update them: the model has those reads and
        updates (writ.lean.clj-model.state), so they are no effect of its own here; any
        other state is.

  A target fn that calls a step is a driver the spec names no :entry for: its routing is
  not checked here, so the proof is not taken to say anything of the code.  So is a fn
  anywhere else in the project that calls one, or code there writ cannot read
  (writ.spec.step-callers, which routing-basis adds to the base this extends)."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.calls :as calls]
            [writ.spec.effects :as effects]
            [writ.spec.env-graph :as env]
            [writ.spec.vars :as vars]))

(defn applies?
  "Is routing (writ.spec.routing/find-routing) of e one this basis is for: e has events,
  and nothing routes its steps in code?"
  [e routing]
  (and (env/env? e) (= :none (:kind routing))))

(def about
  "What a :proved verdict says of a spec this basis is for."
  (str "about the spec's model of an environment-driven system: the graph is the routing and"
       " the environment picks each event; its event fns and step code proved"))

(defn drivers
  "{fn #{step}}: each fn of e's target, not a step, that calls a step of e's graph, read
  from the target's call graph (writ.spec.calls/call-graph); throws when the source
  cannot be read."
  [e]
  (let [steps (bgraph/step-fns e)
        g (calls/call-graph (:target e))]
    (into {} (for [[f cs] g
                   :when (not (contains? steps f))
                   :let [called (set (filter #(and (nil? (namespace %)) (contains? steps %)) cs))]
                   :when (seq called)]
               [f called]))))

(defn- driver-reasons [e]
  (try
    (for [[f called] (sort-by (comp str key) (drivers e))]
      (str "`" f "` calls the step" (when (< 1 (count called)) "s") " "
           (str/join ", " (map #(str "`" % "`") (sort called)))
           ", a driver the spec names no :entry for, so its routing is not checked"))
    (catch Throwable t
      [(str "writ cannot read the target's source to see that no fn drives its steps: " (ex-message t))])))

(defn- step-law-reasons
  "Each fn step of ctx's graph that has no step law among results: nothing says it gives
  only its declared outcomes."
  [{:keys [e gname]} results]
  (let [names (set (map (comp str :law) results))]
    (for [s (sort (bgraph/step-fns e))
          :when (not (contains? names (str gname ":" s)))]
      (str "step `" s "` has no law " gname ":" s ", so that it gives only its declared outcomes is not checked"))))

(defn- event-effects
  "{fn-or-event effects} of what e's events run: each target fn they call, by
  writ.spec.effects/effects-of, and each event's own forms, read as a fn of spec-ns."
  [spec-ns e]
  (let [own (for [[i {:keys [from events with]}] (map-indexed vector (env/ons e))
                  [ev spec] events
                  :let [forms (concat (map second with) (map second (:with spec)) (keep spec [:when :by]))]
                  :when (seq forms)]
              [(str "event " ev " at `" from "`") (symbol (str "writ-event__" i "__" (name ev))) forms])
        extra (into {} (for [[_ nm forms] own] [nm (list* 'defn nm [] forms)]))
        ;; what they do to the spec's declared vars is read as the values it computes
        ;; (writ.spec.vars/purified): the model has those updates, so only other effects count
        names (set (map first (bvars/declared e)))
        pure (fn [forms] (if (seq names) (map #(vars/purified names %) forms) forms))
        forms-of (fn [n] (cond-> (effects/default-forms-of n)
                           (= n (:target e)) pure
                           (= n spec-ns) (-> (concat (vals extra)) pure)))]
    (into {} (concat
               (for [[shown nm] own
                     :let [fx (effects/effects-of (symbol (str spec-ns) (str nm)) forms-of)]
                     :when (seq fx)]
                 [shown fx])
               (for [q (sort (env/target-fns spec-ns e))
                     :let [fx (effects/effects-of q forms-of)]
                     :when (seq fx)]
                 [(str "`" q "`") fx])))))

(defn- effect-reasons [spec-ns e]
  (try
    (for [[shown fx] (sort-by key (event-effects spec-ns e))]
      (str shown " does " (effects/effects-shown fx)
           ", which the model, taking an event to be a function of the state, leaves out"))
    (catch Throwable t
      [(str "writ cannot read what the events run, to see that they do nothing but compute: "
            (ex-message t))])))

(defn basis
  "The basis base (behaviour-induction/routing-basis's, without its cap for a spec with
  no :entry) of ctx's spec, one this basis applies to: with why it does not hold added to
  :unproved, and :about, what a proof resting on it says."
  [{:keys [e spec-ns] :as ctx} results base]
  (let [sn (some-> spec-ns symbol)]
    (-> base
        (update :unproved (fnil into [])
                (concat (driver-reasons e)
                        (step-law-reasons ctx results)
                        (if sn
                          (effect-reasons sn e)
                          ["writ does not know the spec's namespace, to read what its events run"])
))
        (assoc :about about))))
