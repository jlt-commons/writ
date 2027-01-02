(ns writ.spec.behaviour-induction
  "Inductive invariants of a behaviour spec: `(invariant name pred)` says pred holds in every
  reachable state of the graph, a state being where a run is (a step it enters, or an
  outcome in :out it ends in), the value passed there and the spec's vars.  It is proved
  by induction, without walking the graph: the first step's inputs (:in, with the vars as
  the target's source gives them) meet it, and every transition the graph has keeps it.
  `:by` names other invariants, or gives predicates (at every step, or a map of positions
  to predicates, as writ.spec.updr proposes one), that strengthen it when it is not
  inductive on its own: the induction is then over their conjunction, and what is claimed
  is still the invariant alone (Quint's `holds%`).

  The transitions (`transitions`) are every way a run moves from one state to the next:

    :edge     a fn step's outcome to the next step, or to an outcome in :out, through the
              value its `passes` makes (a loop is no more than its edges)
    :fork     a step's outcome to each step an `all` starts or an `any` races
    :join     a fork's step to the step after the join, through every way along its
              branches (writ.spec.behaviour/join-hops), the branches run in turn as the
              composed laws run them
    :nested   a nested spec's outcome to the next step: any value of the shape its
              interface gives that outcome
    :env      an event from outside (an `on`) at a step: for every value of its
              parameters, drawn in turn from their sets, where its guard holds, what
              its :by makes (writ.spec.behaviour-env/transition-form), the vars set
              for each value; a parameter drawn from Int or Nat is one more input
              of the obligation, any integer (or natural)
    :agent    an agent var running the first action pending at it, one per action its
              shape declares, at every step: the run stays where it is, the action's
              fn applied to the agent's value and the action's arguments, the sends it
              makes held after the rest (writ.spec.vars/run-next!, as Clojure runs an
              agent's actions, later, one at a time, in the order they were sent)

  Each is an obligation, an ordinary law (`g#invariant:n:<transition>`), over every value of
  the type the step at its start ranges over (behaviour/carrier: :in, an ann, the shape
  inferred for what reaches it) that meets the invariant there: the transition, run
  through the real fns, reaches a state that meets it again and whose value has the
  type of the step it reaches.  With the obligation on the first step's inputs
  (`g#invariant:n:init`) they are Quint's `Initial` and `Step` cases, and writ's kernel
  checks that they make the invariant hold of every reachable state (writ.lean.reachable,
  `holds%`).  A transition it cannot state (a step with no type to range over, a nested
  spec where the graph declares vars, a fork whose branches update vars) leaves the
  invariant unproved, with the reason.

  A failing obligation is a counterexample to induction: a state that meets the invariant,
  not shown to be reachable, and the transition from it that breaks it (`cti`), as in
  Quint's Induction.lean.  The law `g#invariant:n` walks runs from :in, checking the
  invariant in each state, to tell a real violation, a run that reaches a state breaking
  it, from a state no run may reach.

  Ported in part from Quint (Apache 2.0, see NOTICE): Quint/Steps.lean, Obligation.lean and
  Induction.lean, by way of writ.lean.reachable."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.evidence :as evidence]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.env-run :as env-run]
            [writ.spec.event-basis :as event-basis]
            [writ.spec.step-callers :as step-callers]
            [writ.spec.behaviour-graph :as bgraph :refer [nested? spec-of]]
            [writ.spec.behaviour-route :refer [entry-type]]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.interface :as iface]
            [writ.spec.liveness-par :as par]
            [writ.spec.surface :refer [registry]]
            [writ.spec.vars :as vars]
            [writ.trace :as trace]))

;; --- the invariants a spec declares ---------------------------------------------------------

(defn invariants
  "The invariants of behaviour spec e, by name: [{:name n :preds {position pred} | :all pred :by [..]}]."
  [e]
  (vec (:behaviour-invariants e)))

(defn- steps-of [e] (set (map first (:behaviour-graph e))))

(defn- outs-of
  "The outcomes in :out of e's graph: the keywords its edges reach."
  [e]
  (set (for [[_ edges] (:behaviour-graph e), [_ t] edges :when (keyword? t)] t)))

(defn positions
  "The positions of e that invariant inv claims anything of, the first step first: every step
  (but a join's) for one pred of all steps, else the steps and outcomes its map names, with
  the first step always among them (the induction starts there)."
  [e]
  (let [first-step (ffirst (:behaviour-graph e))]
    (vec (distinct (cons first-step (remove bgraph/join-step? (map first (:behaviour-graph e))))))))

(defn- arity [p]
  (when (and (seq? p) (= 'fn (first p)) (vector? (second p))) (count (second p))))

(defn- position-errors [e invs]
  (let [steps (steps-of e)
        outs (outs-of e)]
    (for [{n :name :keys [preds by]} invs
          p (concat (keys preds) (mapcat keys (filter map? by)))
          :when (not= :all p)
          :let [why (cond (bgraph/join-step? p) "a join, which no run enters with a value of its own"
                          (and (symbol? p) (not (contains? steps p))) "no step of the graph"
                          (and (keyword? p) (not (contains? outs p))) "no outcome in :out the graph reaches"
                          (not (or (symbol? p) (keyword? p))) "neither a step nor an outcome")]
          :when why]
      (str "invariant `" n "` names " (pr-str p) ", " why))))

(defn- by-errors [invs]
  (let [names (set (map :name invs))]
    (concat
      (for [{n :name :keys [by]} invs, b by
            :when (and (symbol? b) (not (contains? names b)))]
        (str "invariant `" n "` is strengthened :by `" b "`, which is no invariant of the spec"))
      (for [{n :name :keys [by]} invs, b by :when (= b n)]
        (str "invariant `" n "` is strengthened :by itself")))))

(defn errors
  "What is wrong with e's invariants, as messages: a position that is no step of the graph
  nor an outcome in :out, a join named, a `:by` that names no invariant of the spec, a
  predicate of the vars in a spec without them."
  [e]
  (let [invs (invariants e)]
    (vec (concat
           (for [[n fs] (frequencies (map :name invs)) :when (< 1 fs)]
             (str "invariant `" n "` is declared more than once"))
           (position-errors e invs)
           (by-errors invs)
           (when-not (seq (bvars/declared e))
             (for [{n :name :keys [preds by]} invs
                   p (concat (vals preds) (mapcat #(if (map? %) (vals %) [%]) (remove symbol? by)))
                   :when (= 2 (arity p))]
               (str "invariant `" n "` reads the vars, (fn [s v] ..), but the spec declares none")))))))

;; --- what holds where ---------------------------------------------------------------------

(defn preds-at
  "The predicates invariant inv says of position p: its own, nil for none."
  [inv p]
  (let [{:keys [preds]} inv]
    (cond (contains? preds p) [(get preds p)]
          (and (contains? preds :all) (symbol? p)) [(get preds :all)]
          :else nil)))

(defn- by-preds
  "The strengthening of inv at p: the preds of each invariant :by names there, and each
  predicate it gives, at every step."
  [e inv p]
  (let [by-name (into {} (map (juxt :name identity) (invariants e)))]
    (vec (mapcat (fn [b] (cond (symbol? b) (preds-at (get by-name b) p)
                               ;; a map of positions to preds: the one at p
                               (map? b) (when (contains? b p) [(get b p)])
                               (symbol? p) [b]))
                 (:by inv)))))

(defn claimed-positions
  "The positions of e's graph inv (or its strengthening) says something of: the first step,
  every step but a join's, and each outcome in :out that it or a :by names."
  [e inv]
  (let [by-name (into {} (map (juxt :name identity) (invariants e)))
        outs (set (for [ks (concat (map (comp keys :preds) (cons inv (keep by-name (filter symbol? (:by inv)))))
                                   (map keys (filter map? (:by inv))))
                        p ks :when (keyword? p) :when (not= :all p)] p))]
    (vec (concat (positions e) (sort-by str outs)))))

(defn- apply-to
  "The test that preds hold of value x and vars map form vm, true for none."
  [preds x vm]
  (let [ts (map #(bh/apply-pred % [x vm] 1) preds)]
    (case (count ts) 0 true 1 (first ts) (cons 'and ts))))

;; --- the transitions -------------------------------------------------------------------------

(defn- target-of
  "The position the edge (from, o) of e leads to: a step, an outcome in :out, or a fork."
  [e from o]
  (get-in (into {} (:behaviour-graph e)) [from o]))

(defn agent-transitions
  "Each agent var of e running an action of its shape, at each step of the graph (but a
  join's): {:id \"step:agent.action\" :from :to :kind :agent :agent sym :action k :args
  [shape ..]}."
  [e]
  (vec (for [s (map first (:behaviour-graph e))
             :when (not (bgraph/join-step? s))
             [a {:keys [actions]}] (sort-by key (bvars/agents e))
             [k args] actions]
         {:id (str s ":" a "." (name k)) :from s :to s :kind :agent :agent a :action k :args args})))

(defn transitions
  "The transitions of ctx's graph, each {:id :from :to :kind ...}: what moves a run from one
  state to the next (see the namespace doc).  :to is a step or an outcome in :out; an edge to
  an outcome in :out that keeps is listed with :to that outcome."
  [{:keys [e] :as ctx}]
  (let [graph (:behaviour-graph e)]
    (vec
      (concat
        (for [[from edges] graph
              :when (not (bgraph/join-step? from))
              [o t] (sort-by (comp str key) edges)
              :when (not (bgraph/join-step? t))
              ;; an event's edge is the environment's, below
              :when (not (benv/edge? e from o))
              to (if (bgraph/fork? t) (rest t) [t])]
          (cond-> {:id (str from ":" (name o) (when (bgraph/fork? t) (str "->" to)))
                   :from from :o o :to to
                   :kind (cond (nested? from) :nested (bgraph/fork? t) :fork :else :edge)}
            (bgraph/fork? t) (assoc :fork (first t))))
        (for [[j edges] graph
              :when (bgraph/join-step? j)
              [o t] (sort-by (comp str key) edges)
              :let [fk (bgraph/fork-of e j)]
              [i h] (map-indexed vector (bh/join-hops ctx j o))]
          (cond-> {:id (str j ":" (name o) (when (pos? i) (str "." (inc i))))
                   :from (or (:fork-from h) (:from fk)) :o o :to t :kind :join :join j :hop h
                   :fork-o (:o fk)}
            ;; branches that interfere through the vars: no hop runs them in turn
            (:unstated h) (assoc :unstated (:unstated h))))
        (benv/transitions e)
        (agent-transitions e)))))

;; --- the obligations -----------------------------------------------------------------------

(defn- vars-map
  "The form of e's vars as a predicate reads them, from the law's binders: {:cash v__cash ..}."
  [e]
  (when (seq (bvars/declared e))
    (into {} (for [[sym] (bvars/declared e)] [(keyword (str sym)) (symbol (str "v__" sym))]))))

(defn- with-vars-form [e body]
  (if (seq (bvars/declared e))
    (list 'writ.spec.vars/with-vars (vec (interleave (bvars/qualified e) (take-nth 2 (bvars/binders e)))) body)
    body))

(defn- var-shapes-test
  "The test that each of e's vars, as vars__post holds them, is of its shape."
  [{:keys [e spec-ns]}]
  (for [[sym t] (bvars/declared e)]
    (iface/shape-test spec-ns t (list (keyword (str sym)) 'vars__post))))

(defn carrier-of
  "The type the values of step p range over in the obligations from it; nil when it has none."
  [ctx p]
  (cond (keyword? p) nil
        ;; a fork's position (writ.spec.liveness-par): the Tuple of its branches' types
        (par/par? p) (par/carrier (:e ctx) #(carrier-of ctx %) p)
        (nested? p) (some-> (spec-of p) second entry-type)
        :else (bh/carrier ctx p)))

(defn- arrival
  "The test that value x' and the vars after the transition (vars__post, where e declares
  vars) make a state at `to` that meets J (the invariant and its strengthening there) and
  that has the type of `to`."
  ([ctx J to x'] (arrival ctx J to x' nil))
  ([{:keys [e spec-ns] :as ctx} J to x' post]
  (let [vm (when (seq (bvars/declared e)) 'vars__post)
        t (carrier-of ctx to)
        tests (concat (when (and (symbol? to) t (not (iface/any?* t))) [(iface/shape-test spec-ns t x')])
                      (when vm (var-shapes-test ctx))
                      (let [j (apply-to (J to) x' vm)] (when-not (true? j) [j])))
        body (case (count tests) 0 true 1 (first tests) (cons 'and tests))]
    (if vm (list 'let ['vars__post (or post (bvars/vars-now e))] body) body))))

(defn- agent-form
  "The body of agent transition tr's obligation from value x, the vars' values the forms of
  src ({sym form}): where the first action pending at agent `a` is tr's, it runs on the
  agent's value with its arguments, the rest of the queue pending, and what it leaves meets
  arrival, the run where it was.  Any other state is none of this transition's."
  [{:keys [e] :as ctx} J {:keys [agent action args from to]} x src]
  (let [a (get src agent)
        h 'h__agent
        fv (find-var (symbol (namespace action) (name action)))
        f (if (:private (meta fv)) (list 'deref (list 'var (symbol fv))) (symbol fv))
        call (list* f (list :value a) (for [i (range (count args))] (list 'clojure.core/nth h (inc i))))
        set-vars (vec (mapcat (fn [q [sym]] [q (if (= sym agent)
                                                   (list 'clojure.core/assoc a :pending
                                                         (list 'clojure.core/vec (list 'clojure.core/rest (list :pending a))))
                                                   (get src sym))])
                              (bvars/qualified e) (bvars/declared e)))
        k (keyword (str agent))]
    (list 'let [h (list 'clojure.core/first (list :pending a))]
          (list 'if (list 'clojure.core/and (list 'clojure.core/vector? h) (list 'clojure.core/= action (list 'clojure.core/first h)))
                (list 'writ.spec.vars/with-vars set-vars
                      (list 'let ['nv__agent call]
                            (arrival ctx J to x (list 'clojure.core/assoc-in (bvars/vars-now e) [k :value] 'nv__agent))))
                true))))

(defn- unstated
  "Why the obligation of transition tr cannot be stated, or nil."
  [{:keys [e] :as ctx} {:keys [from kind]}]
  (cond
    (nil? (carrier-of ctx from))
    (str "step `" from "` has no type its values range over (give it an ann of one parameter)")
    (and (seq (bvars/declared e)) (= :nested kind))
    (bvars/nested-frame e from)))

(defn fork-updates?
  "Does a step a fork from `from` on o starts update the vars (or may it)?"
  [{:keys [e] :as ctx} from o]
  (let [t (target-of e from o)
        graph (into {} (:behaviour-graph e))
        region (fn region [s seen]
                 (if (or (contains? seen s) (not (symbol? s)) (bgraph/join-step? s))
                   seen
                   (reduce (fn [acc x] (region x acc)) (conj seen s)
                           (mapcat bgraph/targets (vals (get graph s))))))]
    (when (bgraph/fork? t)
      (some #(bvars/may-update? ctx %) (reduce (fn [acc b] (region b acc)) #{} (rest t))))))

(defn interleaving-unstated
  "Why transition tr, a fork's, a join's or a nested spec's, is not stated of the
  interleavings or the vars: a fork whose branches update the vars (a state at a branch
  would then change as another runs, which no transition here says), a nested spec where
  the graph declares vars; nil when neither."
  [{:keys [e] :as ctx} tr]
  (cond
    (:unstated tr) (:unstated tr)
    (and (seq (bvars/declared e)) (= :nested (:kind tr)) (bvars/nested-frame e (:from tr)))
    (bvars/nested-frame e (:from tr))
    (and (seq (bvars/declared e)) (contains? #{:fork :join} (:kind tr))
         (fork-updates? ctx (:from tr) (if (= :join (:kind tr)) (:fork-o tr) (:o tr))))
    (str "the steps `" (:from tr) "`'s fork starts update the vars, and an invariant over the vars "
         "is not stated of the interleavings of its branches")))

(defn why-unstated [ctx tr]
  (or (:unstated tr)
      (unstated ctx tr)
      (when (and (seq (bvars/declared (:e ctx))) (contains? #{:fork :join} (:kind tr))
                 (fork-updates? ctx (:from tr) (if (= :join (:kind tr)) (:fork-o tr) (:o tr))))
        (str "the steps `" (:from tr) "`'s fork starts update the vars, and an invariant over the vars "
             "is not stated of the interleavings of its branches"))))

(defn- fixed-vars-form
  "body with e's vars set to the values of vs ({:name value})."
  [e vs body]
  (list 'writ.spec.vars/with-vars
        (vec (interleave (bvars/qualified e) (map (fn [[sym]] (get vs (keyword (str sym)))) (bvars/declared e))))
        body))

(defn- domain-body
  "The form of transition tr's body over the states of a domain: its binders (a nested
  spec's out__nested) each of opts' :binder-values; one with binders and none given ranges
  over more than its start's states."
  [tr {:keys [binders form]} opts]
  (cond
    (empty? binders) form
    ;; each value bound in turn, no fn literal: inside a with-vars the kernel's reading of
    ;; the state refuses one (writ.lean.clj-model.state); past 64 values, a fn over them
    (and (contains? opts :binder-values) (<= (count (:binder-values opts)) 64))
    (let [ys (:binder-values opts)]
      (case (count ys)
        0 true
        1 (list 'let [(first binders) (list 'quote (first ys))] form)
        (cons 'and (for [y ys] (list 'let [(first binders) (list 'quote y)] form)))))
    (contains? opts :binder-values)
    (list 'clojure.core/every? (list 'clojure.core/fn [(first binders)] form) (list 'quote (vec (:binder-values opts))))
    :else (throw (ex-info (str "transition " (:id tr) " ranges over more than its start's states") {}))))

(defn- inner-state?
  "Does a transition of kind set the vars itself, for each value of its parameters: an
  event's over the vars, each from the state the transition starts in, no form around it,
  and an agent's actions."
  [e kind]
  (boolean (or (= :agent kind) (and (contains? #{:env :par-env} kind) (seq (bvars/declared e))))))

(defn- transition-body
  "{:form :binders} of transition tr's obligation (obligation-prop): every way it goes from
  `in` reaches a state J holds of at its end; binders, the values a nested spec's interface
  gives, bound over its shape."
  [{:keys [e] :as ctx} J {:keys [from o to kind hop] :as tr} opts]
  (let [x 'in
        arrive #(arrival ctx J to %)
        ;; an event's vars set for each value of its parameters
        inner (when (inner-state? e kind)
                {:state (if (contains? opts :vars)
                          #(fixed-vars-form e (:vars opts) %)
                          #(with-vars-form e %))})]
    (case kind
      :nested (let [y (symbol "out__nested")]
                {:binders [y (bh/inner-shape from o)]
                 :form (list 'let ['in__1 (bgraph/passing e from o y)] (arrival ctx J to 'in__1))})
      :join {:form (bh/run-hops [hop] x arrive :all 1)}
      :agent {:form (agent-form ctx J tr x (into {} (for [[sym] (bvars/declared e)]
                                                      [sym (if (contains? opts :vars)
                                                             (list 'quote (get (:vars opts) (keyword (str sym))))
                                                             (symbol (str "v__" sym)))])))}
      ;; a fork's interleavings: its entry, and one branch's step from where every branch
      ;; is (writ.spec.liveness-par), the vars set around it
      (:par-enter :par-move) {:form (par/run-form ctx tr arrive :all)}
      :par-env {:form (par/run-form ctx tr arrive :all inner)}
      ;; a parameter from Int or Nat, any integer: one more input of the law
      ;; and one from an interval, outside a domain, whose obligations bind none
      :env (let [lift? (not (or (contains? opts :domain) (contains? opts :domain-form)))]
             {:form (benv/transition-form tr x arrive (assoc inner :intervals lift?))
              :binders (benv/unbounded-binders tr lift?)})
      {:form (bh/run-hops [(bh/outcome-hop ctx from o)] x arrive :all 1)})))

(defn obligation-prop
  "The law of transition tr of ctx's graph for J (position -> preds): from every value of the
  carrier of its start, and every value of the vars' shapes, that meets J there.  The model
  checker (writ.spec.model-check) states it two more ways, opts:

    :domain d   from each state of d, a finite set: [value ..], or [[value var ..] ..], the
                vars in the order `vars` declares them, where e has vars.  The states of d
                need not meet J: the law asks more than the obligation.  With :extra
                [sym ..], each state of d is [value var .. x ..], each x bound to its sym
                for J's predicates to read.  With :bind [sym form ..], each state's
                law has those bound around it, once per state (writ.spec.model-states's
                witness set, read by J).
    :domain-form f  as :domain, the states those form f evaluates to (writ.spec.model-states
                `block-form`: a block of the reachable set the laws share by name).
    :binder-values ys  with :domain or :domain-form, for a nested spec's transition: every
                value ys of the shape its interface gives the outcome, a finite type, in place
                of the binder over that shape.
    :vars vs    from every value of the carrier, the vars set to vs ({:name value}): the
                obligation where J at the start says the vars are vs."
  ([ctx J tr] (obligation-prop ctx J tr nil))
  ([{:keys [e] :as ctx} J {:keys [from kind] :as tr} {:keys [domain] :as opts}]
   (let [x 'in
         vm (vars-map e)
         t (carrier-of ctx from)
         hyp (apply-to (J from) x vm)
         inner? (inner-state? e kind)
         state (fn [vs] (if inner? identity (if vs #(fixed-vars-form e vs %) #(with-vars-form e %))))
         body (transition-body ctx J tr opts)
         binders (vec (concat [x t] (:binders body) (bvars/binders e)))]
     (cond
       (or (contains? opts :domain) (contains? opts :domain-form))
       (let [vs (into (vec (take-nth 2 (bvars/binders e))) (:extra opts))
             form (domain-body tr body opts)
             form ((state nil) form)]
         (list 'clojure.core/every?
               (list 'clojure.core/fn [(if (seq vs) (into [x] vs) x)]
                     (if-let [b (:bind opts)] (list 'clojure.core/let b form) form))
               (if (contains? opts :domain-form) (:domain-form opts) (list 'quote (vec domain)))))
       (contains? opts :vars)
       (let [inner ((state (:vars opts)) (:form body))
             hyp (apply-to (J from) x (when vm (:vars opts)))]
         (list 'forall (vec (concat [x t] (:binders body))) (if (true? hyp) inner (list '=> hyp inner))))
       :else
       (let [inner ((state nil) (:form body))]
         (list 'forall binders (if (true? hyp) inner (list '=> hyp inner))))))))

(def init-values
  "sym -> the value the target's source gives var sym (writ.spec.behaviour-vars/init-values)."
  bvars/init-values)

(defn init-prop
  "The law that the first step's inputs, with the vars as the source gives them, meet J."
  [{:keys [e]} J]
  (let [first-step (ffirst (:behaviour-graph e))
        inits (init-values e)
        declared (bvars/declared e)
        free (vec (mapcat (fn [[sym t]] (when-not (contains? inits sym) [(symbol (str "v__" sym)) t])) declared))
        body (if (seq declared)
               (list 'writ.spec.vars/with-vars
                     (vec (mapcat (fn [q [sym]] [q (if (contains? inits sym) (get inits sym) (symbol (str "v__" sym)))])
                                  (bvars/qualified e) declared))
                     (list 'let ['vars__post (bvars/vars-now e)] (apply-to (J first-step) 'in 'vars__post)))
               (apply-to (J first-step) 'in nil))]
    (list 'forall (into ['in (entry-type e)] free) body)))

(defn J-of
  "position -> the preds of inv and its strengthening there."
  [e inv]
  (fn [p] (vec (concat (preds-at inv p) (by-preds e inv p)))))

(defn- law-base [ctx inv] (str (:gname ctx) "#invariant:" (:name inv)))

(defn obligations
  "The obligations of invariant inv of ctx's spec: {:init law :transitions [{:tr tr :law law |
  :unstated why}]}.  Transitions to an outcome in :out it says nothing of are none of its."
  [{:keys [e] :as ctx} inv]
  (let [J (J-of e inv)
        claimed (set (claimed-positions e inv))
        base (law-base ctx inv)]
    {:init (when (seq (J (ffirst (:behaviour-graph e))))
             {:name (symbol (str base ":init"))
            :kind :invariant
            :oid (str "behaviour.invariant." (:gname ctx) "." (:name inv) ".init")
            :prop (init-prop ctx J)
            :explain (str "the first step's inputs, with the vars as the target's source gives them, must meet invariant `"
                          (:name inv) "`")})
     :transitions
     (vec (for [tr (transitions ctx)
                :when (claimed (:to tr))
                ;; an event's constant sets as the literals of their items, as the model
                ;; checker states them: a law over them reads none of writ's sets
                :let [tr (if (:spec-ns ctx) (benv/resolved-sets (:spec-ns ctx) tr benv/obligation-literal-items) tr)]
                :let [why (why-unstated ctx tr)]]
            (if why
              {:tr tr :unstated why}
              {:tr tr
               :law (cond-> {:name (symbol (str base ":" (:id tr)))
                     :kind :invariant
                     :oid (str "behaviour.invariant." (:gname ctx) "." (:name inv) "." (:id tr))
                     :prop (obligation-prop ctx J tr)
                     :explain (str "from a state at `" (:from tr) "` that meets invariant `" (:name inv) "`"
                                   (when (seq (:by inv)) " and its strengthening")
                                   ", the transition " (:id tr) " must reach one at " (pr-str (:to tr))
                                   " that meets it too")
                     ;; from a position the invariant says no state reaches (a hypothesis
                     ;; no value meets), the obligation holds vacuously, as a ranking's
                     ;; for a transition its region never takes (liveness-rank)
                     :vacuous-ok true}
                     ;; a nested spec's transition is about its interface, the code it
                     ;; runs being that spec's: it holds as that spec's check does
                     (= :nested (:kind tr)) (assoc :kind :behaviour-guard :guard-law true :relies #{(:from tr)})
                     ;; an event with no code keeps the value: a fact of the spec's
                     ;; predicates alone, as a ranking's keep law of it is, so it need
                     ;; not call the target
                     (and (= :env (:kind tr)) (nil? (:by tr))) (assoc :kind :spec-fact :guard-law true :step-of (:gname ctx) :spec-fact true))})))}))

;; --- the runs: a real violation -------------------------------------------------------------

(defn meets?
  "Does value v at position p, the vars vm (symbol keys), meet invariant inv of spec-ns?"
  [spec-ns inv p v vm]
  (let [kvm (into {} (for [[k x] vm] [(keyword (str k)) x]))]
    (every? #(let [f (brun/pred-fn (symbol spec-ns) %)]
               (if (= 2 (arity %)) (f v kvm) (f v)))
            (preds-at inv p))))

(defn- watched
  "Machine m with each step's run calling (on-entry step value) first."
  [m on-entry]
  (update m :steps
          (fn [steps]
            (into {} (for [[s st] steps]
                       [s (if (fn? (:run st))
                            (let [f (:run st)] (assoc st :run (fn [v] (on-entry s v) (f v))))
                            st)])))))

(defn- violation
  "The first state of a run of spec-ns's graph from x, up to depth steps, the vars as they are
  now, that breaks invariant nm: {:walk w :at position :value v :vars {..}}, or nil."
  [spec-ns nm x depth]
  (let [e (get @registry (symbol spec-ns))
        inv (first (filter #(= (symbol (str nm)) (:name %)) (invariants e)))
        refs (vars/refs-of e)
        now #(when (seq refs) (into {} (for [[k v] (vars/values-of refs)] [(symbol (name k)) v])))
        bad (atom nil)
        note! (fn [p v vm] (when (and (nil? @bad) (not (meets? spec-ns inv p v vm)))
                             (reset! bad {:at p :value v :vars vm})))
        ws (doall (brun/walks (watched (brun/machine-of (symbol spec-ns) e #{}) #(note! %1 %2 (now))) x depth))
        step-bad (some? @bad)]
    (doseq [w ws :let [[o v] (:end w)] :when o]
      (when (and (nil? @bad) (note! o v (now)))
        (swap! bad assoc :walk w)))
    (when-let [b @bad]
      ;; a step's breach is seen as the walks run, not which of them ran it: the first walk
      ;; that entered its step on its value (an `any`'s walks each show one branch's)
      (cond-> b step-bad (assoc :walk (or (first (filter (fn [w] (some (fn [[s v]] (and (= s (:at b)) (= v (:value b))))
                                                                       (:seen w)))
                                                         ws))
                                          (first ws)))))))

(defn holds-on-runs?
  "In a law: does every state of each run of spec-ns's graph from x, the vars as with-vars set
  them, meet invariant nm, up to depth steps?  A run cut off at depth is checked as far as it
  went: this law looks for a violation a run reaches, and proves nothing of the states past
  depth, which the induction does."
  [spec-ns nm x depth & _steps]
  (nil? (violation spec-ns nm x depth)))

(defn- cx-get
  "The value counterexample cx gives binder named nm, false and nil included."
  [cx nm]
  (some (fn [[k v]] (when (= nm (str k)) [v])) cx))

(defn violation-trace
  "The run from x that reaches a state breaking invariant nm, as a writ.trace of kind
  :violation, the vars set as the runs law sets them (inits, else the counterexample's)."
  [spec-ns e nm cx depth]
  (let [x (first (cx-get cx "in"))
        inits (init-values e)
        refs (vars/refs-of e)
        vs (mapv (fn [r [sym]] [r (if (contains? inits sym)
                                    (get inits sym)
                                    (first (cx-get cx (str "v__" sym))))])
                 refs (bvars/declared e))
        b (vars/with-vars* vs #(violation spec-ns nm x depth))]
    (when b
      (trace/of-walk (:walk b) {:spec (symbol spec-ns) :kind :violation :invariant (symbol (str nm)) :in x
                                :reachable true :breaks (select-keys b [:at :value :vars])}))))

(defn runs-law
  "The law that invariant inv holds in every state of the runs from :in, walked: a failure is
  a run that reaches a state that breaks it."
  [{:keys [e spec-ns] :as ctx} inv depth]
  (let [inits (init-values e)
        declared (bvars/declared e)
        free (vec (mapcat (fn [[sym t]] (when-not (contains? inits sym) [(symbol (str "v__" sym)) t])) declared))
        ;; the step fns it runs, named so the law is seen to be about the target's code
        call (list* `holds-on-runs? (str spec-ns) (str (:name inv)) 'in depth (sort-by str (filter #(try (ns-resolve (the-ns (:target e)) %) (catch Throwable _ nil))
                                                                                 (bgraph/step-fns e))))]
    {:name (symbol (law-base ctx inv))
     :kind :invariant
     :oid (str "behaviour.invariant." (:gname ctx) "." (:name inv))
     :walked true
     :prop (list 'forall (into ['in (entry-type e)] free)
                 (if (seq declared)
                   (list 'writ.spec.vars/with-vars
                         (vec (mapcat (fn [q [sym]] [q (if (contains? inits sym) (get inits sym) (symbol (str "v__" sym)))])
                                      (bvars/qualified e) declared))
                         call)
                   call))
     :explain (str "every state a run from :in reaches, within " depth " steps, must meet invariant `" (:name inv) "`")}))

(defn laws
  "The laws of ctx's spec's invariants: per invariant, its obligations and the law over its runs."
  [ctx depth]
  (vec (for [inv (invariants (:e ctx))
             :let [{:keys [init transitions]} (obligations ctx inv)]
             law (concat (when init [init]) (keep :law transitions) [(runs-law ctx inv depth)])]
         (assoc law :invariant (:name inv)))))

;; --- a counterexample to induction ----------------------------------------------------------

(defn- env-cti
  "The counterexample to induction of env transition tr from x, the vars pre ({sym value})
  in a spec with them: the first firing of its event that leaves a state breaking invariant
  inv-name (or the first enabled one), a writ.trace of kind :cti."
  [spec-ns e inv-name {:keys [from to o] :as tr} x pre]
  (let [inv (first (filter #(= (str inv-name) (str (:name %))) (invariants e)))
        refs (vars/refs-of e)
        vs (into {} (for [[sym v] pre] [(keyword (str sym)) v]))
        fs (filter #(= o (:event %)) (env-run/enabled (env-run/groups (symbol spec-ns) e from) x refs vs))
        post (fn [f] (into {} (for [[k v] (:vars f)] [(symbol (name k)) v])))
        f (or (first (remove #(and inv (meets? spec-ns inv to (:value %) (post %))) fs)) (first fs))
        on (fn [p m] (merge p m))]
    (trace/trace {:source :induction :kind :cti :spec (symbol spec-ns) :invariant inv-name
                  :transition (:id tr) :reachable :unknown}
                 (cond-> [(on {:kind :step :step from :value x} pre)]
                   f (conj (on (cond-> {:kind :outcome :step from :outcome o :env true :value (:value f)}
                                 (:with f) (assoc :with (:with f)))
                               (post f)))
                   (and f (symbol? to)) (conj (on {:kind :step :step to :value (:value f)} (post f)))
                   (and f (keyword? to)) (conj (on {:kind :end :out to :value (:value f)} (post f))))
                 (if (seq pre) {:vars (mapv first (bvars/declared e))} {}))))

(defn cti
  "The counterexample to induction a failing obligation's counterexample cx gives, a
  writ.trace of kind :cti: the state at the transition's start, which meets the invariant
  but is not shown to be reachable, and what the transition makes of it, which breaks it.
  nil when it cannot be replayed."
  [spec-ns e inv-name {:keys [from to] :as tr} cx]
  (try
    (if (= :env (:kind tr))
      (env-cti spec-ns e inv-name tr (first (cx-get cx "in"))
               (into {} (for [[sym] (bvars/declared e)] [sym (first (cx-get cx (str "v__" sym)))])))
    (let [x (first (cx-get cx "in"))
          refs (vars/refs-of e)
          var-syms (mapv first (bvars/declared e))
          pre (into {} (for [sym var-syms] [sym (first (cx-get cx (str "v__" sym)))]))
          kw->sym (fn [m] (into {} (for [[k v] m] [(symbol (name k)) v])))
          m (brun/machine-of (symbol spec-ns) e #{})
          step (get-in m [:steps from])
          run (fn [] (if (fn? (:run step)) ((:run step) x) nil))
          [r post] (vars/with-vars* (mapv (fn [r sym] [r (get pre sym)]) refs var-syms)
                                    (fn [] (let [r (run)] [r (kw->sym (vars/values-of refs))])))
          oc (when (and r (vector? r)) (brun/outcome-of (keys (:edges step)) r))
          v' (when oc (brun/passed step oc (brun/value-of r)))]
      (trace/trace {:source :induction :kind :cti :spec (symbol spec-ns) :invariant inv-name
                    :transition (:id tr) :reachable :unknown}
                   (cond-> [(merge {:kind :step :step from :value x} pre)]
                     oc (conj (merge {:kind :outcome :step from :outcome oc :value v'} post))
                     (and oc (symbol? to)) (conj (merge {:kind :step :step to :value v'} post))
                     (and oc (keyword? to)) (conj (merge {:kind :end :out to :value v'} post)))
                   {:vars var-syms})))
    (catch Throwable _ nil)))

(defn spec-laws
  "The laws of behaviour spec e's invariants, as a check runs them; [] for a spec with none."
  [spec-ns e opts]
  (if (and (:behaviour-graph e) (entry-type e) (seq (invariants e)))
    (let [ctx (assoc (bh/law-ctx e) :spec-ns spec-ns)]
      (mapv #(update % :prop (fn [p] (bgraph/with-mapped-calls e p)))
            (laws ctx (bh/depth-of e opts))))
    []))

;; --- what the check makes of them -----------------------------------------------------------

(defn- status-of [r] (:status r))

(defn- kernel-checked? [r] (evidence/kernel-checked? r))

(defn kernel-options
  "The :kernel options of a check's opts (true, or a map: {:max-heartbeats n :timeout-ms n})
  as a map."
  [opts]
  (let [k (:kernel opts)] (if (map? k) k {})))

(defn system-check
  "The kernel's check of a spec's composition: build!, its system built and checked (a
  writ.lean.*/spec-system!), in a session of its own from the session's base
  (writ.lean.clj-model.laws/in-composition-session, as check-laws runs a check) so its
  heartbeats and outcome do not depend on what ran earlier in the process and none of its
  declarations stays in the process's session; under kernel options kopts' :max-heartbeats
  and :timeout-ms (writ.lean.config/limits, as a law's) and as one build
  (writ.lean.reachable/budgeted!). {:status :kernel-checked :theorem .. :axioms ..} or
  {:status :not-checked :reason ..}, the reason :budget, as a law's, when the heartbeats ran
  out and :timeout when the safety stop did (:detail its message), else the error's message;
  with :heartbeats, those spent, :ms, its wall time, and :charged-ms, the part charged to the
  safety stop."
  [kopts build!]
  (let [[max-beats timeout-ms] ((requiring-resolve 'writ.lean.config/limits) kopts)]
    (try
      ((requiring-resolve 'writ.lean.clj-model.laws/in-composition-session)
       (fn []
         (let [{:keys [value thrown limit ms charged-ms heartbeats]}
               ((requiring-resolve 'writ.lean.reachable/budgeted!) max-beats timeout-ms build!)
               timing {:ms ms :charged-ms charged-ms :heartbeats heartbeats}]
           (cond (not thrown) (merge value {:status :kernel-checked} timing)
                 limit (merge {:status :not-checked :reason (if (= :heartbeats limit) :budget :timeout)
                               :detail (ex-message thrown)}
                              timing)
                 :else (merge {:status :not-checked :reason (ex-message thrown)} timing)))))
      (catch Throwable t {:status :not-checked :reason (ex-message t)}))))

(defn kernel-reason
  "Why kernel result k (system-check's) is not checked, as the report says it."
  [k]
  (case (:reason k)
    :budget (str "out of heartbeats (" (:heartbeats k) " spent): " (:detail k))
    :timeout (str "stopped by the time limit (" (:charged-ms k) " ms charged to it): " (:detail k))
    (:reason k)))

(defn kernel-system
  "The kernel's check of the composition of invariant inv's obligations (writ.lean.reachable),
  under kernel options kopts (system-check)."
  [e inv obs kopts]
  (system-check kopts
                #(let [ps (or (:positions obs) (claimed-positions e inv))
                       ts (mapv (fn [{:keys [tr]}] {:from (:from tr) :to (:to tr)}) (:transitions obs))]
                   ((requiring-resolve 'writ.lean.reachable/spec-system!) (str (:target e) "." (:name inv)) ps ts))))

(defn- routing-law?
  "Is law name nm, of graph gname, one that ties the code's transitions to the graph's: a
  step giving only its outcomes (g:step), the routing's laws (#route, #cases), a loop's
  (#loop) and what an edge passes on (#same, #passes)?"
  [gname nm]
  (let [q (java.util.regex.Pattern/quote (str gname))]
    (boolean (re-matches (re-pattern (str q ":[^:#]+(#(route|cases|loop)(\\.\\d+)?|:[^:#]+#(same|passes)(\\.\\d+)?)?"))
                         (str nm)))))

(defn routing-basis
  "What an induction over ctx's graph rests on for it to say something of the code: that
  the code takes the graph's transitions and no other, and changes the vars only in its
  steps.  {:laws [{:law :status :kernel}] :unproved [why] :capped [why]}, with :about, what
  a proof resting on it is about, for a spec the environment drives
  (writ.spec.event-basis): the routing laws of results; why the induction does not hold
  of the code (a law of them failed, a route writ cannot read, the driver updating a var
  outside the steps, code elsewhere in the project driving the steps or updating the vars,
  writ.spec.step-callers); why it is at most tested.  A routing law the kernel checked is
  proved, though writ only tested it."
  [{:keys [e gname routing] :as ctx} results]
  (let [laws (vec (for [r results :when (routing-law? gname (:law r))]
                    {:law (:law r) :status (status-of r) :kernel (evidence/kernel-status r)}))
        driver (or (:entry e) (when (contains? #{:driver :graph} (:kind routing)) (:fn routing)))
        outside (bvars/outside-updates e driver)
        event? (event-basis/applies? e routing)
        base {:laws laws
              :unproved (vec (concat
                               (for [l laws :when (not (contains? #{:proved :tested} (:status l)))]
                                 (str "the routing law " (:law l) " is " (name (or (:status l) :not-run))))
                               (when-let [[{:keys [by]}] (seq (:open routing))]
                                 [(str "`" (or by (:fn routing)) "` takes a path whose route writ cannot check")])
                               (when (seq (:errors routing))
                                 [(str "the routing is wrong: " (first (:errors routing)))])
                               (when-let [ups (seq (:updates outside))]
                                 [(str "`" driver "` updates " (str/join ", " (map #(str "`" % "`") (sort ups)))
                                       " outside the steps, a change of the vars the graph has no transition for")])
                               (when-let [why (:unread outside)]
                                 [(str "`" driver "` touches the vars outside the steps in a way writ cannot read: " why)])
                               (step-callers/reasons e (:spec-ns ctx) driver)))
              :capped (vec (concat
                             (when (and (= :none (:kind routing)) (not event?))
                               [(str "the spec names no :entry, so that the code takes only the graph's transitions"
                                     " is not checked")])
                             (for [l laws :when (and (= :tested (:status l)) (not= :kernel-checked (:kernel l)))]
                               (str "the routing law " (:law l) " is tested, not proved"))))}]
    (if event? (event-basis/basis ctx results base) base)))

(defn- unmet?
  "Was obligation result r tested on nothing, no trial meeting its hypothesis
  (:vacuous-ok), and neither proved nor kernel-checked?"
  [r]
  (and (= :tested (status-of r)) (:unreachable-path r) (not (kernel-checked? r))))

(defn- decided?
  "Is obligation result r proved, or tested on values that met its hypothesis?"
  [r]
  (and (contains? #{:proved :tested} (status-of r)) (not (unmet? r))))

(defn- kernel-summary
  "The kernel's check of invariant inv of e: its composition (kernel-system), checked only
  when every obligation result of rs and routing law of basis is kernel-checked too."
  [e inv obs rs basis opts]
  (let [sys (kernel-system e inv obs (kernel-options opts))
        unchecked (concat (remove kernel-checked? rs)
                          (remove #(= :kernel-checked (:kernel %)) (:laws basis)))]
    (cond (not= :kernel-checked (:status sys)) sys
          (seq unchecked)
          (assoc sys :status :not-checked
                 :reason (str "the kernel checks the composition (" (:theorem sys)
                              "), but not every obligation and routing law it rests on: "
                              (str/join ", " (map :law unchecked))))
          :else sys)))

(defn- summary
  "What invariant inv of ctx's spec came to, given the check's results by law name."
  [{:keys [e] :as ctx} inv by-name basis opts]
  (let [obs (obligations ctx inv)
        laws (concat (when (:init obs) [(:init obs)]) (keep :law (:transitions obs)))
        rs (map #(get by-name (:name %)) laws)
        runs (get by-name (symbol (law-base ctx inv)))
        unstated (vec (distinct (keep :unstated (:transitions obs))))
        ;; failed on a value: a counterexample to induction.  Failed with none, or
        ;; inconclusive (its hypothesis never met, say), is no verdict
        cx? #(and (= :failed (status-of %)) (seq (:counterexample %)))
        failed (filter cx? rs)
        undecided (remove #(or (cx? %) (decided? %)) rs)
        verdict (cond (= :failed (status-of runs)) :violated
                      (seq failed) :not-inductive
                      (or (seq unstated) (seq undecided) (seq (:unproved basis))) :unproved
                      ;; a tested obligation the kernel checked is proved
                      (and (every? #(or (= :proved (status-of %)) (kernel-checked? %)) rs)
                           (empty? (:capped basis))) :proved
                      :else :tested)
        unstated (-> unstated
                     (into (for [r undecided] (str (:law r) " is not decided"
                                                   (when (unmet? r) ": no trial met its hypothesis, and it is not proved"))))
                     (into (:unproved basis)))
        kernel (when (:kernel opts)
                 (cond (seq unstated) {:status :not-checked :reason (first unstated)}
                       (seq failed) {:status :not-checked :reason "an obligation fails"}
                       :else (kernel-summary e inv obs rs basis opts)))]
    (cond-> {:invariant (:name inv) :verdict verdict :by (:by inv)
             :obligations (vec (for [[l r] (map vector laws rs)]
                                 {:law (:name l) :status (status-of r) :cti? (boolean (cx? r))
                                  :kernel (evidence/kernel-status r)}))
             :unstated unstated
             :routing (select-keys basis [:laws :capped :about])}
      kernel (assoc :kernel kernel))))

(defn with-synthesized
  "Summary s of x (an invariant or a property) with what a search found for it, if one ran."
  [s x]
  (cond-> s (:synthesized x) (assoc :synthesized (:synthesized x))))

(defn synthesis-text
  "What the search for a strengthening (writ.spec.updr, by way of writ.spec.synthesis) found,
  as the report says it."
  [{:keys [by frame none refused undecided violated] :as syn}]
  (cond
    by (str "a strengthening was synthesized (UPDR, inductive at frame " frame "), and is proved as any :by is;"
            " paste it as :by " (pr-str [by]))
    (contains? syn :found) "no strengthening needed: the search found it inductive as it is"
    none (str "no universal strengthening over the spec's vocabulary makes it inductive: "
              (count none) " structures, the first in an initial state, each next in a successor of a state"
              " containing the one before, the last breaking it")
    violated (str "an initial state breaks it: " (pr-str violated))
    refused (str "no strengthening searched: " refused)
    undecided (str "no strengthening found: " undecided)))

(defn- verdict-text
  [{:keys [invariant verdict by obligations unstated kernel routing synthesized]}]
  (str "  invariant `" invariant "`"
       (when (seq by) (str ", strengthened by " (str/join ", " (map pr-str by))))
       ": "
       (case verdict
         :proved (str "inductive, its " (count obligations) " obligations proved"
                      (when (seq (:laws routing)) ", as are the routing laws it rests on"))
         :tested (str "inductive by test, its " (count obligations) " obligations tested, "
                      (count (filter #(= :proved (:status %)) obligations)) " of them proved")
         :not-inductive (str "not inductive: "
                             (str/join ", " (map :law (filter :cti? obligations)))
                             " fails from a state that meets it, which no run is shown to reach"
                             (when-not (seq by) "; strengthen it with :by"))
         :violated "broken by a run from :in"
         :unproved (str "unproved: " (str/join "; " unstated)))
       (when (seq (:laws routing))
         (str "\n    rests on the routing laws " (str/join ", " (map :law (:laws routing)))))
       (when (and (= :proved verdict) (:about routing))
         (str "\n    proved " (:about routing)))
       (when (and (= :tested verdict) (seq (:capped routing)))
         (str "\n    at most tested: " (str/join "; " (:capped routing))))
       (when synthesized
         (str "\n    synthesis: " (synthesis-text synthesized)))
       (when kernel
         (str "\n    kernel: " (if (= :kernel-checked (:status kernel))
                                  (str "holds% checked (" (:theorem kernel) ")")
                                  (str "not checked, " (kernel-reason kernel)))))))

(defn results-with
  "The check's results with each failing obligation of spec-ns's invariants carrying its
  counterexample to induction (:cti) and each failing runs law the run that breaks it (:run),
  and a summary per invariant (:summaries, each with its :text)."
  [spec-ns e results opts]
  (let [ctx (assoc (bh/law-ctx e) :spec-ns spec-ns)
        depth (bh/depth-of e opts)
        invs (invariants e)
        tr-of (into {} (for [inv invs, {:keys [tr law]} (:transitions (obligations ctx inv)) :when law]
                         [(:name law) [inv tr]]))
        runs-of (into {} (for [inv invs] [(symbol (law-base ctx inv)) inv]))
        results (mapv (fn [r]
                        (cond
                          (and (= :failed (:status r)) (seq (:counterexample r)) (tr-of (:law r)))
                          (let [[inv tr] (tr-of (:law r))]
                            (if-let [t (cti spec-ns e (:name inv) tr (:counterexample r))]
                              (assoc r :cti t)
                              r))
                          (and (= :failed (:status r)) (seq (:counterexample r)) (runs-of (:law r)))
                          (if-let [t (violation-trace spec-ns e (:name (runs-of (:law r))) (:counterexample r) depth)]
                            (-> r (assoc :run t) (dissoc :detail))
                            r)
                          :else r))
                      results)
        by-name (into {} (map (juxt :law identity) results))
        basis (routing-basis ctx results)
        sums (mapv #(let [s (with-synthesized (summary ctx % by-name basis opts) %)] (assoc s :text (verdict-text s))) invs)]
    {:results results :summaries sums}))
