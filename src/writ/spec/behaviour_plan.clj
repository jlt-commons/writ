(ns writ.spec.behaviour-plan
  "A behaviour spec as `plan` prints it and `mermaid` draws it.  The plan
  is made from what check reads (writ.spec.behaviour-reading/describe): the
  interface, each step with the fn or spec it binds to, its edges, how
  its outcomes are read and the laws it gets, composed or walked and
  why; the temporal patterns and how each is checked; the routing; the
  loops and how each is shown to stop; and the static errors.  Nothing
  is run."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-chain :as chain]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-reading :as breading]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.env-graph :as env]
            [writ.spec.interface :as iface]
            [writ.spec.returns :as returns]
            [writ.spec.routing :as routing]
            [writ.spec.static :refer [refines-of]]))

;; --- phrases ----------------------------------------------------------------------

(defn- outcomes-shown
  "Items xs as a phrase: a, b and c."
  [xs]
  (let [xs (map str xs)]
    (case (count xs)
      0 "none"
      1 (first xs)
      (str (str/join ", " (butlast xs)) " and " (last xs)))))

(defn- either
  "Items xs as a phrase: a, b or c."
  [xs]
  (let [xs (map str xs)]
    (if (next xs) (str (str/join ", " (butlast xs)) " or " (last xs)) (first xs))))

(defn- pred-shown
  "Predicate p as the plan shows it: a fn form's body, or a fn's name."
  [p]
  (pr-str (if (and (seq? p) (contains? '#{fn fn*} (first p))) (nth p 2) p)))

(defn- code-reading-shown
  "How the code of step, with edges, gives its outcomes: the tags its
  return paths carry, the outcomes its calls of other steps give, and
  whether some paths compute the tag."
  [e defns step edges]
  (let [ps (returns/step-returns (:target e) step defns {:steps (bgraph/step-fns e)})
        tags (sort-by str (distinct (keep #(bgraph/tagged-as (keys edges) (:tag %)) ps)))
        called (set (keep :call ps))
        by-call (for [[o t] (sort-by (comp str key) edges)
                      :when (and (contains? called t) (not (some #{o} tags)))]
                  (str o " by its call of `" t "`"))
        open (filter :open ps)]
    (cond
      (empty? ps) "the tags its code returns, but writ cannot read its code"
      (and (seq open) (empty? tags) (empty? by-call)) "computed, not read from the code, so its laws test them"
      :else (str "the tags its code returns, " (outcomes-shown (concat (map str tags) by-call))
                 (when (seq open) "; some paths compute the tag, and the laws test those")))))

(defn- state-outcomes-shown
  "The outcomes of a step that is a state: the state each edge's result
  is in."
  [given edges]
  (str "the state its result is in, "
       (outcomes-shown (for [[o t] (sort-by (comp str key) edges)]
                         (str o " " (cond (not (keyword? t)) (str "in " t)
                                          (get given o) (pred-shown (get given o))
                                          :else "in none of the graph's states"))))))

(defn- step-reading
  "How step's outcomes are read, as a phrase: by its spec's :out, the
  `outcomes` predicates, types, or the tags its code returns."
  [e defns step edges]
  (let [given (get (bgraph/outcomes-given e) step)
        refs (refines-of e)]
    (cond
      (bgraph/join-step? step)
      (let [{:keys [members combine]} (get-in e [:behaviour-joins step])]
        (if combine
          (str "its steps' combined, by its combination, "
               (outcomes-shown (for [[o vs] (sort-by (comp str key) combine)]
                                 (str o " when they give " (either (map pr-str (sort-by str vs)))))))
          (str "its steps' combined: :ok when " (outcomes-shown members)
               " each give :ok, else the first other outcome, in that order")))
      (bgraph/nested? step) (str "its spec's :out, " (outcomes-shown (sort (keys (:out (second (bgraph/spec-of step)))))))
      (some symbol? (keys edges))
      (str "types, " (outcomes-shown (for [o (keys edges)]
                                       (if-let [r (get refs o)]
                                         (str o ", a " (pr-str (:base r)) " where " (pr-str (:pred r)))
                                         (str o " " (pred-shown (get given o)))))))
      (contains? (bgraph/step-states e) step) (state-outcomes-shown given edges)
      given (str "`outcomes` predicates, "
                 (outcomes-shown (for [[o p] (sort-by (comp str key) given)] (str o " " (pred-shown p)))))
      (nil? defns) "the tags its code returns"
      :else (code-reading-shown e defns step edges))))

(defn- step-law-about
  "What step law item it says, in a few words."
  [{:keys [kind outcome pred preds to derived clause]}]
  (let [on (when outcome (str "on " outcome ", "))]
    (case kind
      :ensures (str on "ensures " (pred-shown pred))
      :when (str "gives " outcome " only when " (pred-shown pred))
      :when-clause (str "clause " (inc clause) " of its guard for " outcome " fails on its own for some input")
      :changes (str on "changes only " (str/join ", " (map pr-str pred)))
      :at (str "at it, " (str/join " and " (map pred-shown preds)))
      :out (str "on " outcome ", what it passes on has the shape " (if derived "inferred for " ":out gives ")
                to ", " (pr-str pred)))))

(defn- route-about
  "What route law suffix (#route or #route.k) of step says."
  [routing step suffix]
  (let [k (if-let [[_ k] (re-find #"#route\.(\d+)" suffix)] (dec (parse-long k)) 0)
        {:keys [outcome to]} (nth (filter #(= step (:from %)) (:laws routing)) k)
        d (:fn routing)]
    (str "where `" d "` sends " step "'s result to " (if (symbol? to) (str "`" to "`") to)
         ", it is not in " outcome ", over `" d "`'s input")))

(defn- law-about
  "What law l of step s says, in a few words, from its name's suffix
  after `g:step` and the step law items (describe)."
  [gname routing {:keys [step edges items chained? run-outcomes]} l]
  (let [nm (str (:name l))
        suffix (subs nm (count (str gname ":" step)))
        outs (sort-by str (keys edges))]
    (cond
      (get items nm) (str (step-law-about (get items nm))
                          (when (and (:guard-law l) (not= :when-clause (:kind (get items nm))))
                            ", against its interface alone"))
      (:guard-law l)
      (str "on :" (second (re-find #"^:(.*):ensures$" suffix)) ", ensures "
           (pred-shown (:pred (some #(when (= :ensures (:kind %)) %) (vals items))))
           ", against its interface alone")
      (and (= "" suffix) chained?)
      (str "every run from it ends in one of the outcomes it leads to, " (either run-outcomes))
      (= "" suffix) (str "every result is in " (if (next outs) "one of its outcomes, " "its outcome, ") (either outs))
      (str/starts-with? suffix "#cases") "no two of its predicates hold of one result"
      (str/starts-with? suffix "#route") (route-about routing step suffix)
      (= "#loop" suffix) "what comes round its loop to it is of its type again"
      (str/ends-with? suffix "#same") (str "what takes :" (second (re-find #"^:(.*)#same$" suffix)) " is passed on unchanged")
      (str/starts-with? suffix ":")
      (str "some input gives " (or (some #(when (= suffix (str ":" (name %))) (str %)) outs) suffix))
      :else (:explain l))))

(defn- paths-shown [ps] (str (count ps) (if (next ps) " paths" " path")))

(defn- joined-shown
  "How join step's laws range over what reaches it, r (join-reach)."
  [e step r]
  (str "laws over what " (:from (bgraph/fork-of e step)) " passes on, each step it joins run on it, branch by"
       " branch, and their results combined, composed from :in ("
       (paths-shown (:paths (val (first (sort-by (comp str key) (:by r))))))
       "), so they may be proved; the order the branches run in does not change what they give"))

(defn- composed-shown
  "How a step's laws range over what reaches it by paths ps, composed."
  [ps]
  (let [ups (distinct (map (comp :from last) ps))
        roots (distinct (keep #(when (= :nested (:root (first %))) (:from (first %))) ps))
        loops (distinct (keep #(when (= :loop (:root (first %))) (:from (first %))) ps))
        from-in? (some #(not (:root (first %))) ps)
        shown (str/join " and " (concat (when from-in? [":in"])
                                        (when (seq roots)
                                          [(str "the interface of " (outcomes-shown roots) ", not its code")])
                                        (for [l loops] (str "what reaches " l ", the root of its loop"))))]
    (str "laws over what " (outcomes-shown ups) (if (next ups) " pass" " passes") " on, composed from " shown
         " (" (paths-shown ps) "), so they may be proved")))

(defn- reach-shown
  "How step's laws range over what reaches it, r (reach-of), a phrase."
  [e depth i step r]
  (cond
    (:none r) (str "no laws over what reaches it: " (:none r) "; an ann of its input gives it some")
    (:loop-root r) (str "laws over any " (pr-str (:type r))
                        (when (:hyp (ffirst (:paths r))) " that meets its `at`")
                        ", what reaches it from :in and round its loop, composed, so they may be proved")
    (:chained r) (str "laws read from the code of " (:chained r) ", which starts the steps it joins and joins them"
                      " itself, over what reaches " (:chained r) ", composed, so they may be proved")
    (:by r) (joined-shown e step r)
    (:walk r) (str "laws walk runs from :in through the real fns, as " (:walk r)
                   ", so they are only tested; a run cut off at :depth " depth " is inconclusive, which fails")
    (zero? i) "laws over :in, composed, so they may be proved"
    (= 1 (count (:params (get (:anns e) step))))
    (str "laws over its ann's type, " (pr-str (:type r)) ", so they may be proved")
    :else (composed-shown (:paths r))))

(defn- frame-shown
  "The lines of a step's plan for what the code says it reads and
  changes: the keys of its input it reads, and whether what reaches it
  brings them; per outcome, its frame (writ.spec.behaviour-chain)."
  [{:keys [frame reads]}]
  (str (when (seq (:keys reads))
         (str "\n      reads " (chain/shown-keys (:keys reads))
              (if (seq (:unshaped reads))
                (str "; not checked against what " (str/join " and " (:unshaped reads))
                     " passes on, whose shape writ does not know")
                ", each brought by something that reaches it")))
       (when (seq frame)
         (apply str "\n      frame, what it changes of the map it is given, read from its code"
                (for [[o f] frame] (str "\n        " o ": " (chain/show-frame f)))))))

;; --- the plan ---------------------------------------------------------------------

(defn- plan-routing
  "The routing lines of a behaviour graph's plan, d (describe)."
  [{:keys [routing errors route-laws]}]
  (let [{:keys [kind transitions open]} routing
        f (:fn routing)
        calls (sort (distinct (for [{:keys [from to by how]} transitions :when (and (= :call how) (= from by))]
                                [from to])))
        calls-shown (str/join ", " (for [[a b] calls] (str a " calls " b)))
        exact (fn [they?] (if they?
                            "; every edge is a route they take, and they take no other"
                            "; every edge is a route it takes, and it takes no other"))]
    (str "\n  routing: "
         (case kind
           nil (if (seq errors) "not read, for the static errors" "read once there is code")
           :none "nowhere; the code does not route the graph (a caller does), so there is nothing to check"
           :graph (str "`" f "` routes through writ.run, which follows the graph, so the routing is the graph"
                       " and there is nothing to check; its recorded runs are held to it")
           :steps (str "the steps call each other: " calls-shown (exact true))
           :driver (str "the driver `" f "`, " (if (:entry-named routing) "named by :entry" "found by its name")
                        (when (seq calls) (str ", and the steps: " calls-shown))
                        (exact (seq calls))))
         (when (seq route-laws)
           (str "\n    left to laws, where its tests do not decide an outcome: " (str/join ", " route-laws)))
         (apply str (for [{:keys [path why]} open]
                      (str "\n    a path whose route writ cannot check, " why ": " (routing/show path)))))))

(defn- plan-loops
  "The loops of a behaviour graph, in the graph and in the code that
  routes it, and how each is shown to stop."
  [{:keys [graph-loops code-loops depth env?]}]
  (if (and (empty? graph-loops) (empty? code-loops))
    "\n  loops: none"
    (str "\n  loops"
         (apply str (for [[c passes? root at?] graph-loops]
                      (str "\n    " (str/join " -> " c)
                           (cond
                             passes?
                             (str ", which passes on its input unchanged (the #same laws), so the steps on it"
                                  " compose over the paths that do not go round it")
                             root
                             (str ", which changes what it passes on; at `" root "`, its root, what comes round is"
                                  " any value of its type" (when at? " that meets its `at`")
                                  ", so the steps after it compose from there, and " root "#loop"
                                  (when at? " and its `at` law") " show" (when-not at? "s") " the loop keeps that")
                             env?
                             (str ", which events from outside move round: the steps on it are read from runs,"
                                  " every state they reach searched, or runs sampled")
                             :else
                             (str ", which changes what it passes on, and no step on it has a type to range over"
                                  " (the first step, or one with an ann): the steps it leads to walk runs, each cut off at :depth "
                                  depth ", and a law a cut-off run decides is inconclusive")))))
         (apply str (for [[f {:keys [bounded why]}] code-loops]
                      (if bounded
                        (str "\n    `" f "` loops over its states, which bound it: no path through it comes back to a state, so it stops")
                        (str "\n    `" f "` loops: " why "; check passes it only if it descends or has a :decreases measure")))))))

(defn- env-lines
  "The events that may arrive at step, as the plan shows them: each with
  where it leads, its guard, the sets its parameters are drawn from, and
  its effect."
  [e step]
  (let [row (get (into {} (:behaviour-graph e)) step)]
    (apply str
           (for [{:keys [with events]} (env/groups-at e step)
                 {event :event to :to guard :when by :by :as ev} events]
             (str "
      " (if (contains? row event) "" (str event " -> " to ", "))
                  "event " event " from outside"
                  (when (seq with) (str ", with " (str/join ", " (for [[k f] with] (str (name k) " drawn from " (pr-str f))))
                                        " shared by the `on`'s events"))
                  (when (seq (:with ev)) (str ", with " (str/join ", " (for [[k f] (:with ev)] (str (name k) " drawn from " (pr-str f))))))
                  (when guard (str ", when " (pr-str (nth guard 2))))
                  (when by (str ", passing on " (pr-str (nth by 2)))))))))

(defn- plan-step
  "One step of a behaviour graph's plan."
  [e {:keys [gname routing depth defns]} {:keys [step i nested? edges reach laws notes] :as st}]
  (let [w (+ 2 (apply max 0 (map (comp count str :name) laws)))]
    (str "\n    " step "  "
         (cond (:wait? st) "a wait step: no code, every outcome an event from outside"
               nested? (str "the spec " (first (bgraph/spec-of step)) ", by its interface")
               (bgraph/join-step? step) (str "the join " (bgraph/join-shown e step) ", which has no code")
               (contains? (bgraph/step-states e) step)
               (str "the state " (pred-shown (get (bgraph/step-states e) step)) ", stepped by `" (:step e) "`")
               (get (bgraph/step-maps e) step)
               (str "done by " (pr-str (bgraph/mapped-call e step 's)))
               :else (str "fn `" step "`"))
         (when (zero? i) ", the first step")
         (when-let [j (bgraph/joined-by e step)]
           (str ", a step " (bgraph/join-shown e j) " waits for; it runs at once with the others"))
         (apply str (for [[o t] edges
                          :let [f (get (bgraph/passes-of e) [step o])]]
                      (str "\n      " o " -> " t
                           (when f (str ", passing on " (pr-str (nth f 2)) ", " (first (second f)) " its value")))))
         (env-lines e step)
         (when-not (:wait? st) (str "\n      outcomes: " (step-reading e defns step edges)))
         (frame-shown st)
         (when nested?
           (str "\n      its interface, :in and :out, is checked by " (first (bgraph/spec-of step))
                ", and what this spec says of what it hands on rests on that check: it holds only as that check does"))
         (when (and reach (seq laws) (or (not nested?) (some (complement :guard-law) laws))) (str "\n      " (reach-shown e depth i step reach)))
         (apply str (for [l laws]
                      (str "\n        " (format (str "%-" w "s") (str (:name l))) (law-about gname routing st l))))
         (apply str (for [n notes] (str "\n      " n))))))

(defn- plan-in
  "The line of the plan that says what the first step takes: :in, the
  nested spec's :in, or its ann's type."
  [e d]
  (let [entry (ffirst (:behaviour-graph e))]
    (cond (contains? e :in) (str "\n  in: " (pr-str (:in e)))
          (bgraph/nested? entry) (str "\n  in: " (pr-str (:in (second (bgraph/spec-of entry))))
                                      ", the :in of " entry ", the first step")
          (:in-type d) (str "\n  in: " (pr-str (:in-type d)) ", from the ann of " entry ", the first step"))))

(defn- shape-source
  "How the plan says where a shape of :out comes from."
  [d shape derived?]
  (cond (not derived?) ""
        (:no-code? d) ", inferred once there is code"
        (iface/any?* shape) ", not inferred: writ cannot tell from the code what reaches it"
        (iface/shown-any? shape) ", inferred from the code (Any where writ cannot tell)"
        :else ", inferred from the code"))

(defn- plan-out
  "The lines of the plan for :out: each outcome with its shape, given or
  inferred."
  [e d]
  (let [iface (:interface d)
        w (+ 2 (apply max 0 (map (comp count str) (keys iface))))]
    (when (seq iface)
      (str "\n  out" (when-not (seq (:out e)) ", its outcomes the ones the edges reach")
           (apply str (for [[o {:keys [shape derived?]}] iface]
                        (str "\n    " (format (str "%-" w "s") (str o)) (pr-str shape)
                             (shape-source d shape derived?))))))))

(defn- pattern-how
  "How a temporal pattern is checked, as the plan says it."
  [depth env? {:keys [how why run]}]
  (case how
    :holds (str "holds over the graph: " (or why "no path of it breaks it") "; no law")
    :broken (str "broken by the graph, whatever the values: " run)
    :composed "a law over the runs, composed from :in, so it may be proved"
    :walked (if env?
              (str "a law over the runs from :in, as " why "; tested, not proved")
              (str "a law that walks runs from :in, as " why ", so it is only tested; a run cut off at :depth "
                   depth " before it decides the pattern is inconclusive, which fails"))
    :law "a law over the runs, once there is code"
    :none (str "not checked: " why)))

(defn- plan-patterns
  "The temporal patterns of a behaviour graph's plan, d (describe)."
  [{:keys [patterns depth env?]}]
  (when (seq patterns)
    (let [w (+ 2 (apply max (map (comp count :name) patterns)))]
      (str "\n  patterns"
           (apply str (for [pt patterns]
                        (str "\n    " (format (str "%-" w "s") (:name pt)) (pr-str (:form pt))
                             "\n      " (pattern-how depth env? pt))))))))

(defn plan-text
  "Behaviour spec e of spec-ns as a section of its plan: its interface,
  its steps with how their outcomes are read and the laws they get, the
  routing, the loops and the static errors.  Nothing is run."
  [spec-ns e]
  (when (:behaviour-graph e)
    (let [d (cond-> (assoc (breading/describe spec-ns e) :env? (env/env? e))
              (:entry e) (assoc-in [:routing :entry-named] true))]
      (str "\n\nbehaviour graph `" (:gname d) "`"
           (plan-in e d)
           (plan-out e d)
           (when (:no-code? d) (str "\n  `" (:target e) "` has no code yet: the steps are not read, and the laws not made"))
           "\n  steps"
           (apply str (map #(plan-step e d %) (:steps d)))
           (plan-patterns d)
           (benv/plan-lines e (:gname d))
           (plan-routing d)
           (plan-loops d)
           (when (seq (:errors d))
             (str "\n  static errors" (apply str (for [m (:errors d)] (str "\n    " m)))))))))

;; --- the diagram ------------------------------------------------------------------

(defn- diagram-id [prefix x]
  (let [id (str prefix (str/replace (if (keyword? x) (str "out_" (name x)) (str x)) #"[^A-Za-z0-9_]" "_"))]
    (if (contains? #{"end" "state" "note"} id) (str id "_") id)))

(defn- diagram-lines
  "The lines of behaviour spec e's graph as a stateDiagram-v2 body, ids
  prefixed by prefix, indented by pad: each step a state, a nested spec
  a composite state holding its own graph, each :out outcome a final
  state, an event from outside an edge labelled `(event)`, and a wait
  step named `(waits)`.  seen holds the targets drawn around it."
  [e prefix pad seen]
  (let [id #(diagram-id prefix %)
        graph (:behaviour-graph e)
        events (set (for [[s ev] (env/env-edges e)] [s ev]))
        waits (env/wait-steps e)
        line #(str "\n" pad %)]
    (str (line (str "[*] --> " (id (ffirst graph))))
         (apply str (for [[step] graph]
                      (let [[_ ie] (when (and (bgraph/nested? step) (not (contains? seen step))) (bgraph/spec-of step))]
                        (cond
                          ie (str (line (str "state \"" step "\" as " (id step) " {"))
                                  (diagram-lines ie (str (id step) "__") (str pad "  ") (conj seen (:target e)))
                                  (line "}"))
                          ;; a join waits for the steps it names
                          (bgraph/join-step? step) (line (str "state " (id step) " <<join>>"))
                          (contains? waits step) (line (str "state \"" step " (waits)\" as " (id step)))
                          :else (line (str "state \"" step "\" as " (id step)))))))
         (apply str (for [o (bgraph/outs-of e)] (line (str "state \"" o "\" as " (id o)))))
         ;; all starts its steps at once at a fork; any races them, the first to finish going on
         (apply str (for [[step edges] graph, [o t] (sort-by (comp str key) edges) :when (bgraph/fork? t)]
                      (line (str "state " (id (str (first t) "_" step "_" (name o)))
                                 (if (= 'all (first t)) " <<fork>>" " <<choice>>")))))
         (apply str (for [[step edges] (concat graph (sort-by (comp str key) (env/extra-edges e))), [o t] edges
                          :let [lbl (str (if (keyword? o) (name o) (str o))
                                         (when (contains? events [step o]) " (event)"))]]
                      (if (bgraph/fork? t)
                        (let [f (id (str (first t) "_" step "_" (name o)))]
                          (str (line (str (id step) " --> " f " : " lbl))
                               (apply str (for [b (rest t)] (line (str f " --> " (id b)))))))
                        (line (str (id step) " --> " (id t) " : " lbl)))))
         (apply str (for [o (bgraph/outs-of e)] (line (str (id o) " --> [*]")))))))

(defn diagram
  "Behaviour spec e's graph as a mermaid stateDiagram-v2: each step a
  state, each edge labelled with its outcome, each :out outcome a final
  state, and a nested spec a composite state holding its graph."
  [e]
  (str "stateDiagram-v2" (diagram-lines e "" "  " #{(:target e)})))
