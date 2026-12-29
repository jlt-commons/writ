(ns writ.spec.behaviour-vars
  "The state vars of a behaviour spec (`vars`): what each step reads and updates of them,
  the static checks over them, and how the laws carry them.

  Effects.  A step's effect on the vars is read from its code and the code of every fn it
  calls, through the project's sources: the vars it reads, the vars it updates (and how
  many times, on its longest path), or why writ cannot tell (a var passed as a value, an
  update inside a fn literal, an agent's send: writ.lean.clj-model.state refuses them, and
  so the laws over that step are tested only).  As in Quint's effect system (quint/src/
  effects, Apache-2.0, Copyright 2022 Informal Systems), a step is pure, a view (it reads
  vars only) or an action (it updates some), and several steps at once may not touch what
  another updates.  Unlike Quint, which allows one update of a var per step, a Clojure step
  may update a var several times: its updates run in order, each over the value the one
  before left, which is exactly what the state-passing model does.

  Static checks: each var is a def of the target holding an atom, ref or volatile, with no
  validator, whose value has its shape; a `changes` cap lists every var the step updates
  (the vars it leaves out must stay as they were); a relation over vars (`ensures` of four
  arguments, `at` of two) is given only where the spec declares vars; and no step an `any`
  races updates a var (the losers run on).  Branches of an `all` may interfere (one
  updates a var another reads or updates, `interference`): where they do not, the order
  they run in changes no var and no value, so the composed laws' reading of the branches
  one after the other (writ.spec.behaviour) holds; where they do, those laws are not
  stated, and the model checker and the ranks take every interleaving of their steps.  A
  law's predicate (an `at`, `ensures` or `when`, a temporal pattern's) may read the vars but
  update none, as a Quint invariant may only read state variables.

  Laws.  Every law of the graph quantifies the vars as well, over their shapes, and sets
  them before it runs (writ.spec.vars/with-vars), so a law ranges over every state of the
  vars, not just the one the program is in; a step that updates a var leaves it in its
  shape, `g:step:vars`, so the shapes are an invariant of every run."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.evidence :as evidence]
            [writ.lean.clj-model.state :as st]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.effects :as effects]
            [writ.spec.interface :as iface]
            [writ.spec.vars :as vars]))

;; --- the declared vars ---------------------------------------------------------------------

(defn agent-shape?
  "Is shape t an agent's, (Agent T {action [A ..] ..})?"
  [t]
  (and (seq? t) (= 'Agent (first t))))

(defn- action-key-of
  "The state's name of action symbol f of e's target (writ.lean.clj-model.state/action-key),
  or nil when it names no fn."
  [e f]
  (try (st/action-key (the-ns (:target e)) f) (catch Throwable _ nil)))

(defn actions-of
  "{action-key [arg-shape ..]} of agent shape t of e: the actions its steps may send, each
  named as the state names it."
  [e t]
  (into (sorted-map) (for [[f as] (nth t 2 {})] [(or (action-key-of e f) (keyword "writ.unresolved" (str f))) (vec as)])))

(defn agent-state-shape
  "The shape of the state of an agent of shape t, (Agent T {action [A ..]}): its value and
  the actions sent to it that have not run, in the order they were sent, each [action arg
  ..], the action a Keyword (which ones the code may send is checked statically, against
  the shape's actions: var-errors), its arguments of their shapes.  Actions of one list of
  argument shapes are one Tuple, of several an Or of them."
  [e t]
  (let [sigs (distinct (vals (actions-of e t)))]
    {:value (second t)
     :pending (list 'Vec (case (count sigs)
                           0 '(Tuple)
                           1 (list* 'Tuple 'Keyword (first sigs))
                           (cons 'Or (for [args sigs] (list* 'Tuple 'Keyword args)))))}))

(defn agent-type
  "The name of the closed record type of agent var sym's state, which `vars` declares."
  [sym]
  (symbol (str "Agent__" sym)))

(defn declared
  "[[sym shape] ..] of behaviour spec e's vars, in the order written, an agent's the type
  of its state, (Closed {:value T :pending (Vec ..)}) (agent-state-shape), named by
  agent-type."
  [e]
  (mapv (fn [[sym t]] [sym (if (agent-shape? t) (agent-type sym) t)]) (:behaviour-vars e)))

(defn agents
  "{sym {:value T :actions {action-key [arg-shape ..]}}} of e's agent vars."
  [e]
  (into {} (for [[sym t] (:behaviour-vars e) :when (agent-shape? t)]
             [sym {:value (second t) :actions (actions-of e t)}])))

(defn qualified
  "The vars of e as a law names them, target-qualified."
  [e]
  (mapv #(symbol (str (:target e)) (str (first %))) (declared e)))

(defn- var-of [e sym]
  (try (ns-resolve (the-ns (:target e)) sym) (catch Throwable _ nil)))

(defn- find-source [v] ((requiring-resolve 'writ.lean.clj-model.laws/find-source) v))

(defn- refs-of
  "{var {:key :kind}} of e's declared vars that resolve to references."
  [e]
  (into {} (for [[sym] (declared e)
                 :let [v (var-of e sym) k (st/kind-of v)]
                 :when (and v k)]
             [v {:key (st/var-key v) :kind k}])))

(defn- value-shape-ok?
  "Does the value var v holds have shape t, read at spec-ns's types?"
  [spec-ns t v]
  (try (true? (boolean (binding [*ns* (the-ns (or spec-ns 'user))]
                         (eval (iface/shape-test spec-ns t (list 'quote (vars/state-of v)))))))
       (catch Throwable _ false)))

(defn- undeclared-errors
  "A reference of e's target its `vars` leave out, where it declares some: the steps may
  share it, and writ would read its updates as effect code."
  [e]
  (when (seq (declared e))
    (let [names (set (map first (declared e)))]
      (for [[sym v] (sort-by key (try (ns-interns (the-ns (:target e))) (catch Throwable _ {})))
            :when (and (st/kind-of v) (not (contains? names sym)))]
        (str "`" sym "` of " (:target e) " holds " (if (= :agent (st/kind-of v)) "an agent" (str "a" (when (= :atom (st/kind-of v)) "n") " " (name (st/kind-of v))))
             " the spec's `vars` do not declare; declare it, with the shape of its value, or keep it out of the target")))))

(defn declaration-errors
  "What is wrong with e's `vars`: a name that is no var of the target, one that holds no
  atom, ref, volatile or agent, an agent not declared (Agent T {action [A ..]}) or a
  reference that is no agent declared so, an action that names no fn, one that is not a
  cell of its own (a validator, a watch, an error handler, the same reference as another, a
  reference in its value), a value not of its shape; and a reference of the target they
  leave out."
  [spec-ns e]
  (let [indep (into {} (reverse (st/independence-problems
                                  (filter st/kind-of (keep #(var-of e (first %)) (declared e))))))]
   (concat
   (undeclared-errors e)
   (for [[sym t] (declared e)
        :let [v (var-of e sym)
              k (st/kind-of v)
              where (str "`vars`: `" sym "`")]
        :let [raw (some (fn [[s r]] (when (= s sym) r)) (:behaviour-vars e))]
        err [(cond
               (nil? v) (str where " is no var of " (:target e))
               (nil? k) (str where " holds no atom, ref, volatile or agent, so it is no state a step updates")
               (and (= :agent k) (not (agent-shape? raw)))
               (str where " holds an agent: give its shape as (Agent T {action [arg-shape ..] ..}), the shape of its"
                    " value and the fns the steps send it, with their arguments' shapes")
               (and (agent-shape? raw) (not= :agent k))
               (str where " is declared (Agent ..), but holds no agent")
               (and (agent-shape? raw) (not (and (= 3 (count raw)) (map? (nth raw 2))
                                                 (every? (fn [[f as]] (and (symbol? f) (vector? as))) (nth raw 2)))))
               (str where " takes (Agent T {action [arg-shape ..] ..}), had " (pr-str raw))
               (and (agent-shape? raw) (some (fn [[f]] (nil? (action-key-of e f))) (nth raw 2)))
               (str where "'s action `" (first (first (filter (fn [[f]] (nil? (action-key-of e f))) (nth raw 2))))
                    "` names no fn of " (:target e))
               (get indep v) (str where " is not a cell of its own: " (get indep v)
                                  "; writ models the vars whose updates it can say")
               (not (value-shape-ok? spec-ns t v))
               (str where " holds " (pr-str @@v) ", which is not of its shape " (pr-str t)))]
        :when err]
    err))))

;; --- effects (after Quint's effect inference) ----------------------------------------------

(defn- step-roots
  "The vars of the fns that do step of e: its fn, or the fns a `step` form maps it to."
  [e step]
  (if-let [fs (get (bgraph/step-maps e) step)]
    (keep #(try (find-var %) (catch Throwable _ nil)) fs)
    (keep identity [(var-of e step)])))

(defn- flat-log
  "The entries of state-source log `log`, those of every branch of a choice as well."
  [log]
  (mapcat (fn [[op x :as entry]] (if (= :alt op) (mapcat flat-log x) [entry])) log))

(defn- path-updates
  "{k n} of the most times each var is updated on one path through log, a call counting the
  updates (callee v) gives of the fn it calls, and a choice its branch that updates it most."
  [log callee]
  (reduce (fn [acc [op x]]
            (case op
              (:update :send) (update acc x (fnil inc 0))
              :call (merge-with + acc (callee x))
              :alt (merge-with + acc (apply merge-with max {} (map #(path-updates % callee) x)))
              acc))
          {} log))

(defn- fn-effects
  "{var {:reads #{k} :log log :calls #{var} :unread why}} of each fn of touches."
  [refs touches]
  (into {} (for [f touches]
             [f (try (let [{:keys [log]} (st/state-source f (find-source f) refs touches)
                           flat (flat-log log)]
                       {:reads (set (for [[op k] flat :when (= :read op)] k))
                        :log log
                        :calls (set (for [[op v] flat :when (= :call op)] v))})
                     (catch clojure.lang.ExceptionInfo x
                       {:unread (or (some-> (ex-data x) :why (str ": " (pr-str (:form (ex-data x)))))
                                    (ex-message x))}))])))

(defn- updates-of
  "{k n} of fn f of fx on its longest path, through the fns it calls (a call back into a fn
  already on the way counts nothing more)."
  ([fx f] (updates-of fx f #{}))
  ([fx f on-way]
   (if (contains? on-way f)
     {}
     (path-updates (get-in fx [f :log]) #(updates-of fx % (conj on-way f))))))

(defn- mode-of
  "Quint's modes, of a step: :pure reads and updates no var, :view only reads, :action
  updates."
  [{:keys [reads updates]}]
  (cond (seq updates) :action (seq reads) :view :else :pure))

(defn other-effects
  "effects/effects-of q, with what the code of e's target does to e's declared vars read as
  the values it computes (vars/purified), so only its other effects count."
  [e q]
  (let [names (set (map first (declared e)))]
    (if (empty? names)
      (effects/effects-of q)
      (effects/effects-of q (fn [n]
                              (cond->> (effects/default-forms-of n)
                                (= n (:target e)) (map #(vars/purified names %))))))))

(defn- state-beyond
  "Why the fns roots, of e, may change state other than e's declared vars, through state or
  interop anywhere they reach (an atom of another namespace, one that is a declared var's
  alias there): writ cannot then say which vars they change.  nil when they do not."
  [e roots]
  (first (for [r (sort-by str roots)
               :let [q (symbol r)
                     found (try (select-keys (other-effects e q) [:state :host])
                                (catch Throwable _ nil))]
               :when (seq found)]
           (str "it does " (effects/effects-shown found) ", state the vars do not name"))))

(defn nested-frame
  "Why nested step s of e may change e's vars, or nil when it leaves them as they were: the
  frame of a nested spec across its interface (writ-c7d.12).  The outer spec sees a nested
  one by its :in and :out alone, so its step keeps the outer vars when no code the nested
  spec runs (its steps' fns, its :entry, its events' fns, and so on into the specs it nests)
  touches state other than the nested spec's own vars (state-beyond), and none of those
  holds a reference one of e's vars holds.  A nested spec's own vars are its state, which
  its interface hides: its laws range over every value of them, so its :out holds whatever
  they are."
  ([e s] (nested-frame e s #{}))
  ([e s seen]
   (let [[ins ie] (bgraph/spec-of s)
         outer (set (keep #(some-> (var-of e (first %)) deref) (declared e)))]
     (cond
       (nil? ie) (str "`" s "`'s spec is not found, so what its code does to the vars is not read")
       (contains? seen s) nil
       :else
       (let [roots (set (concat (mapcat #(step-roots ie %) (bgraph/step-fns ie))
                                (keep #(some->> % (var-of ie)) [(:entry ie)])
                                (keep #(let [v (try (ns-resolve (the-ns ins) %) (catch Throwable _ nil))]
                                         (when (var? v) v))
                                      (filter symbol? (tree-seq coll? seq (:behaviour-ons ie))))))
             shared (first (for [[sym] (declared ie)
                                 :let [v (var-of ie sym)]
                                 :when (and v (some #(identical? % (deref v)) outer))]
                             sym))]
         (or (when shared
               (str "`" s "` is a nested spec whose var `" shared "` holds a reference this spec's vars hold,"
                    " which its interface does not relate across"))
             (when-let [why (state-beyond ie roots)]
               (str "`" s "` is a nested spec whose code " (str/replace-first why #"^it " "")
                    ", which its interface does not relate to this spec's vars"))
             (first (keep #(nested-frame e % (conj seen s))
                          (filter bgraph/nested? (map first (:behaviour-graph ie)))))))))))

(defn step-effects
  "{step {:reads #{sym} :updates {sym n} :mode m}} of each fn step of e that touches a
  declared var, with :unread why where writ cannot read what it does, or it changes state
  the vars do not name (state-beyond); a step that touches none is :pure.  Through every fn
  the step calls."
  [e]
  (let [refs (refs-of e)
        by-key (into {} (for [[v {:keys [key]}] refs] [key (symbol (str (:name (meta v))))]))]
    (if (empty? refs)
      {}
      (into {} (for [step (sort (bgraph/step-fns e))
                     :let [roots (set (step-roots e step))
                           touches (st/touching (set (keys refs)) find-source roots)
                           fx (fn-effects refs touches)
                           reach (loop [todo (vec (filter touches roots)) seen #{}]
                                   (if-let [f (peek todo)]
                                     (recur (into (pop todo) (remove seen (get-in fx [f :calls]))) (conj seen f))
                                     seen))
                           unread (or (first (keep #(get-in fx [% :unread]) (sort-by str reach)))
                                      (state-beyond e roots))
                           eff {:reads (set (map by-key (mapcat #(get-in fx [% :reads]) reach)))
                                :updates (update-keys (apply merge-with + {} (map #(updates-of fx %) (filter touches roots)))
                                                      by-key)}]]
                 [step (cond-> (assoc eff :mode (mode-of eff)) unread (assoc :unread unread))])))))

(defn outside-updates
  "What the code e's :entry (or driver, the fn that routes e's graph when e names no
  :entry) runs, other than its steps, does to e's declared vars: the driver and the fns it
  calls, not through a step.  {:updates #{sym}} of the vars it updates, with :unread why
  where writ cannot read it; {} when it touches none, or there is no driver."
  ([e] (outside-updates e (:entry e)))
  ([e driver]
   (let [refs (refs-of e)
         entry (some->> driver (var-of e))]
     (if (or (empty? refs) (nil? entry))
       {}
       (let [by-key (into {} (for [[v {:keys [key]}] refs] [key (symbol (str (:name (meta v))))]))
             steps (set (mapcat #(step-roots e %) (bgraph/step-fns e)))
             touches (st/touching (set (keys refs)) find-source #{entry})
             fx (select-keys (fn-effects refs touches) (remove steps touches))
             reach (loop [todo (if (contains? fx entry) [entry] []) seen #{}]
                     (if-let [f (peek todo)]
                       (recur (into (pop todo) (remove #(or (seen %) (steps %) (not (contains? fx %)))
                                                       (get-in fx [f :calls])))
                              (conj seen f))
                       seen))
             unread (first (keep #(get-in fx [% :unread]) (sort-by str reach)))
             ups (set (for [f reach, [op k] (flat-log (get-in fx [f :log])) :when (contains? #{:update :send} op)] (by-key k)))]
         (cond-> {}
           (seq ups) (assoc :updates ups)
           unread (assoc :unread unread)))))))

(defn effect-notes
  "What the report says of the steps of e whose effects on the vars writ cannot read."
  [e]
  (for [[step {:keys [unread]}] (sort-by (comp str key) (step-effects e)) :when unread]
    (str "step `" step "` touches the spec's vars in a way writ does not model (" unread
         "), so its laws are tested, not taken to the kernel")))

;; --- static checks over the effects ----------------------------------------------------------

(defn- cap-of
  "The vars a `changes` frame lets change: the symbols in its vector."
  [ks]
  (set (filter symbol? ks)))

(defn- changes-errors
  "A `changes` that leaves out a var its step updates: for every outcome, or for each
  outcome when the step updates a var no outcome's cap lets it."
  [e fx]
  (for [{:keys [kind all by] st :step} (:behaviour-step-laws e)
        :when (= :changes kind)
        :let [ups (set (keys (get-in fx [st :updates])))
              allowed (if by (apply set/union (map cap-of (vals by))) (cap-of all))
              bad (sort (remove allowed ups))]
        :when (seq bad)]
    (str "`changes " st "` does not let it update " (str/join ", " (map #(str "`" % "`") bad))
         ", but its code does: a var a frame leaves out must stay as it was")))

(defn- relation-errors
  "An `ensures` of (fn [s s' v v']) or an `at` of (fn [s v]) in a spec with no vars."
  [e]
  (when (empty? (declared e))
    (for [{:keys [kind all by] st :step} (:behaviour-step-laws e)
          :let [ns ({:ensures #{4} :at #{2} :when #{3 4}} kind)]
          :when ns
          p (if by (vals by) [all])
          :when (and (seq? p) (= 'fn (first p)) (contains? ns (count (second p))))]
      (str "`" (name kind) " " (if (= :all st) "" st) "` takes "
           (case kind
             :at "(fn [s v] ...), the vars"
             :ensures "(fn [s s' v v'] ...), the vars before and after"
             :when (if (= 3 (count (second p))) "(fn [s s' v] ...), the vars" "(fn [s s' v v'] ...), the vars before and after"))
           " as well, but the spec declares no `vars`; give them, or say it of the values alone"))))

(defn- branches
  "Each fork of e's graph with the steps of its branches: [[t kind [[b #{step}] ..]] ..]."
  [e]
  (let [graph (into {} (:behaviour-graph e))]
    (for [[_ edges] (:behaviour-graph e)
          [_ t] (sort-by (comp str key) edges)
          :when (bgraph/fork? t)]
      [t (first t) (for [b (rest t)] [b (if (= 'all (first t)) (:steps (bgraph/region graph b)) #{b})])])))

(defn- touched [fx steps k]
  (set (mapcat #(if (= k :reads) (get-in fx [% :reads]) (keys (get-in fx [% :updates]))) steps)))

(defn interference
  "{fork [var ..]} of the `all` forks of e whose branches interfere through the vars: one
  updates a var another reads or updates (Bernstein's conditions fail), so the order the
  branches run in may change what they give.  Such a fork is no error: a law that reads its
  branches one after the other does not hold of it (writ.spec.behaviour refuses those), and
  the model checker and the ranks take every interleaving of their atomic steps."
  [e fx]
  (into {} (for [[t kind brs] (branches e)
                 :when (= 'all kind)
                 :let [clash (sort (set (for [[i [_ s1]] (map-indexed vector brs)
                                              [_ s2] (drop (inc i) brs)
                                              :let [w1 (touched fx s1 :updates) w2 (touched fx s2 :updates)]
                                              v (set/union (set/intersection w1 (set/union w2 (touched fx s2 :reads)))
                                                           (set/intersection w2 (touched fx s1 :reads)))]
                                          v)))]
                 :when (seq clash)]
             [t (vec clash)])))

(defn concurrency-errors
  "Steps at once whose effect on the vars writ cannot read, and a step an `any` races
  that updates a var (the steps that lose the race run on, which no transition says).
  Branches of an `all` that interfere through the vars (`interference`) are no error:
  their interleavings are modelled where a law reads them."
  [e fx]
  (concat
    (for [[t _ brs] (branches e)
          [_ steps] brs
          s (sort steps)
          :when (get-in fx [s :unread])]
      (str "step `" s "`, which `" (pr-str t) "` runs at once with others, touches the spec's vars in a way"
           " writ does not model (" (get-in fx [s :unread]) "), so writ cannot tell that the steps do not interfere"))
    (for [[t kind brs] (branches e)
          :when (= 'any kind)
          [b] brs
          :let [ups (touched fx [b] :updates)]
          :when (seq ups)]
      (str "`" (pr-str t) "` races `" b "`, which updates " (str/join ", " (map #(str "`" % "`") (sort ups)))
           "; the steps that lose the race run on, so a raced step may not update a var"))))

(defn joined-interference
  "Why the branches of the `all` that join j starts are not read one after the other:
  they interfere through the vars (interference, from the steps' effects fx), so the
  order they run in may change what reaches the join; nil when they do not."
  [e fx j]
  (when (seq (declared e))
    (let [{:keys [from o]} (bgraph/fork-of e j)
          t (get (into {} (get (into {} (:behaviour-graph e)) from)) o)
          vs (get (interference e fx) t)]
      (when (seq vs)
        (str "the branches `" (pr-str t) "` starts interfere through "
             (str/join ", " (map #(str "`" % "`") vs)) ", so the order they run in may change what they give")))))

(defn interference-notes
  "What the report says of e's forks whose branches interfere through the vars."
  [e]
  (when (seq (declared e))
    (for [[t vs] (interference e (step-effects e))]
      (str "the branches `" (pr-str t) "` starts interfere through " (str/join ", " (map #(str "`" % "`") vs))
           ": the laws that read them one after the other are not stated; the model checker and a"
           " rank take every order of their steps"))))

(defn- fn-forms
  "The (fn ...) forms in x, not those inside another."
  [x]
  (cond (and (seq? x) (contains? '#{fn fn*} (first x))) [x]
        (coll? x) (mapcat fn-forms x)
        :else nil))

(defn- law-preds
  "[[where (fn ...)] ..]: the predicates of e's step laws and temporal patterns, and its
  events' guards and the sets they draw from."
  [e]
  (concat
    (for [{:keys [kind all by] st :step} (:behaviour-step-laws e)
          p (fn-forms (if by (vals by) [all]))]
      [(str "`" (name kind) (when (symbol? st) (str " " st)) "`") p])
    (for [pat (:behaviour-patterns e)
          p (fn-forms (rest pat))]
      [(str "`" (pr-str pat) "`") p])
    ;; an event's guard and the sets it draws from are views of the state, as quint's
    ;; guards are: its :by alone may update the vars
    (for [{:keys [from events with]} (:behaviour-ons e)
          [where f] (concat (for [[k f] with] [(str "`on " (pr-str from) "`'s " (name k)) f])
                            (for [[ev spec] events
                                  [where f] (concat (for [[k f] (:with spec)] [(str ev "'s " (name k)) f])
                                                    (when (:when spec) [[(str ev "'s :when") (:when spec)]]))]
                              [(str "`on " (pr-str from) "`, " where) f]))
          p (fn-forms f)]
      [where p])))

(def ^:private update-ops
  '#{swap! reset! swap-vals! reset-vals! vswap! vreset! alter commute ref-set})

(defn- pred-updates
  "The keys of the vars predicate p, read in spec-ns, updates, itself or through the fns it
  calls; or, where writ cannot read what it does to them, :maybe when p names an update op."
  [e spec-ns p]
  (let [refs (refs-of e)
        sns (the-ns (or spec-ns 'user))
        roots (set (keep #(when (symbol? %) (let [v (try (ns-resolve sns %) (catch Throwable _ nil))]
                                              (when (var? v) v)))
                         (tree-seq coll? seq p)))
        touches (st/touching (set (keys refs)) find-source roots)
        fx (fn-effects refs touches)]
    (try (let [{:keys [log]} (st/state-source nil {:form p :ns (ns-name sns)} refs touches)]
           (set (keys (path-updates log #(updates-of fx %)))))
         (catch clojure.lang.ExceptionInfo _
           (when (some #(and (var? %) (= "clojure.core" (str (ns-name (:ns (meta %)))))
                             (contains? update-ops (:name (meta %))))
                       roots)
             :maybe)))))

(defn pred-errors
  "A law of e whose predicate updates a var: as a Quint invariant may only read state
  variables, a law may read the vars, not change them, for it runs while the law checks the
  state it would change."
  [spec-ns e]
  (let [by-key (into {} (for [[v {:keys [key]}] (refs-of e)] [key (symbol (str (:name (meta v))))]))]
    (for [[where p] (law-preds e)
          :let [ups (pred-updates e spec-ns p)]
          :when (seq ups)]
      (str where " updates "
           (if (= :maybe ups)
             "the state in its predicate"
             (str/join ", " (map #(str "`" % "`") (sort (map by-key ups)))))
           ": a law, a guard or a set may read the vars, not change them"))))

(defn- logs-fn
  "(fn [v]) the state-source log of fn v of e, under e's declared vars, memoized; [] for a
  fn that touches none of them, or that writ cannot read (its :unread says why elsewhere)."
  [refs]
  (memoize (fn [v] (try (:log (st/state-source v (find-source v) refs (st/touching (set (keys refs)) find-source #{v})))
                        (catch Throwable _ [])))))

(defn- ops-in
  "Every read, update and send in log, through the fns it calls."
  [log logs]
  (letfn [(walk [log seen]
            (mapcat (fn [[op x :as entry]]
                      (case op
                        (:read :update :send) [entry]
                        :call (when-not (contains? seen x) (walk (logs x) (conj seen x)))
                        :alt (mapcat #(walk % seen) x)
                        nil))
                    log))]
    (distinct (walk log #{}))))

(defn- sends-in
  "[[k action nargs] ..] of every send in log, through the fns it calls."
  [log logs]
  (for [[op k a n] (ops-in log logs) :when (= :send op)] [k a n]))

(defn own-updates
  "The vars step of e updates (or sends to) in its own code: through the fns it calls but
  not through the steps of the graph it calls, whose updates are theirs.  For a step that
  calls the next itself, these are the updates before (or around) the hand-off; with none,
  the vars it hands on are those it was entered with."
  [e step]
  (let [refs (refs-of e)]
    (if (empty? refs)
      #{}
      (let [logs (logs-fn refs)
            steps (set (mapcat #(step-roots e %) (bgraph/step-fns e)))
            own (set (step-roots e step))
            key->sym (into {} (for [[v {:keys [key]}] refs] [key (symbol (str (:name (meta v))))]))]
        (letfn [(walk [log seen]
                  (mapcat (fn [[op x]]
                            (case op
                              (:update :send) [x]
                              :call (when-not (or (contains? seen x) (and (contains? steps x) (not (contains? own x))))
                                      (walk (logs x) (conj seen x)))
                              :alt (mapcat #(walk % seen) x)
                              nil))
                          log))]
          (set (map key->sym (walk (mapv (fn [r] [:call r]) own) #{}))))))))

(defn chained-var-problem
  "Why the laws over the vars of step, which calls the steps it leads to in its own code,
  cannot be read off its code paths, or nil: they are, with the vars as it hands on to the
  next step those it was entered with, so only where its own code updates none of them."
  [e step]
  (when-let [ups (seq (sort (own-updates e step)))]
    (str "`" step "` updates " (str/join ", " (map #(str "`" % "`") ups))
         " in its own code before it calls the step it leads to, and a law of what it hands on reads the vars"
         " as the code path does not keep them")))

(defn code-hop-problem
  "Why a law over the vars of the step reach r leads to cannot be composed, or nil: a hop on
  its way is one a step makes in its own code (calling the next), and that step updates a
  var itself, which the hop, read off the code, does not carry."
  [e r]
  (first (for [p (:paths r), h p
               :when (and (not (:run h)) (not (:root h)) (not (:join h)) (symbol? (:from h)))
               :let [why (chained-var-problem e (:from h))]
               :when why]
           why)))

(defn agent-hop
  "The first agent var a step before step on reach r's paths reads or sends to, with that
  step: [step agent], or nil (fx: e's step-effects, or nil to work them out).  Its actions
  may run between that step and this one, which composing the steps one after the other
  leaves out."
  [e fx r]
  (let [ags (set (keys (agents e)))]
    (when (seq ags)
      (let [fx (or fx (step-effects e))]
        (first (for [p (:paths r), h p
                     :let [s (or (:fork-from h) (:from h))]
                     :when (symbol? s)
                     :let [{:keys [reads updates]} (get fx s)
                           a (first (filter #(or (contains? reads %) (contains? updates %)) (sort ags)))]
                     :when a]
                 [s a]))))))

(defn agent-note
  "{:none why} for reach r of a step after one that touches an agent (agent-hop), else nil."
  [e fx r]
  (when-let [[s a] (agent-hop e fx r)]
    {:none (str "`" s "`, a step before it, touches agent `" a "`, whose actions may run"
                " between the steps; an invariant or model check states that")}))

(defn agent-use-errors
  "What is wrong with how e's code uses its agent vars: a step that is not atomic over one
  (it reads it twice, or after sending to it: writ.lean.clj-model.state/agent-problem), a
  send of an action the agent's shape does not declare, or with another number of
  arguments, and an action that touches the vars itself, but for sending to an agent (it
  runs on the agent's thread, at once with the steps, so it would not be one move)."
  [e]
  (let [ags (agents e)
        refs (refs-of e)
        logs (logs-fn refs)
        key->sym (into {} (for [[v {:keys [key]}] refs] [key (symbol (str (:name (meta v))))]))
        agent-keys (set (map #(keyword (str %)) (keys ags)))]
    (when (seq ags)
      (concat
        (for [step (sort (bgraph/step-fns e))
              :let [log (mapv (fn [r] [:call r]) (step-roots e step))]
              k (sort agent-keys)
              :let [why (st/agent-problem log k logs)]
              :when why]
          (str "step `" step "` is no single move over agent `" (name k) "`: " why
               "; read it once, before any send to it"))
        (for [step (sort (bgraph/step-fns e))
              [k a n] (sends-in (mapv (fn [r] [:call r]) (step-roots e step)) logs)
              :let [sym (key->sym k)
                    decl (get-in ags [sym :actions])]
              :when (and sym decl)
              :let [why (cond (not (contains? decl a)) (str "sends `" sym "` " a ", which its shape does not declare among "
                                                            (vec (keys decl)))
                              (not= n (count (get decl a))) (str "sends `" sym "` " a " with " n " arguments, where its shape"
                                                                 " declares " (count (get decl a))))]
              :when why]
          (str "step `" step "` " why))
        (for [[sym {:keys [actions]}] (sort-by key ags)
              [a] actions
              :let [v (try (find-var (symbol (namespace a) (name a))) (catch Throwable _ nil))
                    flat (when v (ops-in [[:call v]] logs))
                    bad (first (for [[op x] flat :when (contains? #{:read :update} op)] x))]
              :when bad]
          (str "agent `" sym "`'s action " a " touches `" (key->sym bad) "`: an action runs on the agent's thread,"
               " at once with the steps, so it may only send to agents"))))))

(defn var-errors
  "Every static error of e's vars, run with the code's other static checks."
  [spec-ns e]
  (let [decl (vec (declaration-errors spec-ns e))
        rel (vec (relation-errors e))]
    (if (or (seq decl) (seq rel) (empty? (declared e)))
      (into decl rel)
      (let [fx (step-effects e)]
        (vec (concat (changes-errors e fx) (concurrency-errors e fx) (pred-errors spec-ns e) (agent-use-errors e)))))))


;; --- where a run starts ----------------------------------------------------------------------

(def ^:private init-heads '#{atom ref volatile! agent})

(defn- data? [x]
  (let [ok (atom true)]
    (walk/postwalk #(do (when (and (symbol? %) (not (contains? '#{true false nil} %))) (reset! ok false)) %) x)
    @ok))

(defn init-values
  "sym -> the value the target's source gives var sym, (def sym (atom <data>)), for each of
  e's vars whose source gives data; the others are left out (the first step's obligation
  then ranges over every value of their shapes)."
  [e]
  (let [target (:target e)
        forms (try (let [f (some-> (str (str/replace (str target) "." "/") ".clj") (str/replace "-" "_"))
                             url (or (clojure.java.io/resource f)
                                     (clojure.java.io/resource (str/replace f #"\.clj$" ".cljc")))]
                         (when url (read-string (str "[" (slurp url) "]"))))
                   (catch Throwable _ nil))
        declared (set (map first (declared e)))]
    (into {} (for [f forms
                   :when (and (seq? f) (= 'def (first f)) (contains? declared (second f)))
                   :let [init (last f)]
                   :when (and (seq? init) (contains? init-heads (first init)) (= 2 (count init)) (data? (second init)))]
               [(second f) (if (= 'agent (first init)) {:value (second init) :pending []} (second init))]))))

(defn with-init-vars
  "Law prop p, a forall or exists over runs from :in, with e's vars as a run starts with
  them: each set to the value the target's source gives it (init-values), and a var whose
  source gives none ranging over its shape, as the law's binder.  A law over runs says
  what the program's runs do, and they start from the vars' initial values, as a TLA+
  behaviour starts in Init."
  [e p]
  (if (and (seq (declared e)) (seq? p) (contains? '#{forall exists} (first p)))
    (let [[q bs body] p
          inits (init-values e)
          free (vec (mapcat (fn [[sym t]] (when-not (contains? inits sym) [(symbol (str "v__" sym)) t])) (declared e)))]
      (list q (into (vec bs) free)
            (list 'writ.spec.vars/with-vars
                  (vec (mapcat (fn [q [sym]] [q (if (contains? inits sym) (get inits sym) (symbol (str "v__" sym)))])
                               (qualified e) (declared e)))
                  body)))
    p))

;; --- the laws carry the vars ---------------------------------------------------------------

(defn binders
  "The law binders of e's vars: [v__cash Int ...]."
  [e]
  (vec (mapcat (fn [[sym t]] [(symbol (str "v__" sym)) t]) (declared e))))

(defn vars-now
  "The form of the vars' values now, keyed by name."
  [e]
  (list 'writ.spec.vars/vars-now (qualified e)))

(defn call-step
  "The form running step on x and then body, the vars read before (vars__pre) and after
  (vars__post) the call where e declares any."
  [e step x body]
  (if (empty? (declared e))
    (list 'let ['out (list step x)] body)
    (list 'let ['vars__pre (vars-now e) 'out (list step x) 'vars__post (vars-now e)] body)))

(defn with-vars
  "Law prop p, a forall or exists, over e's vars as well, set for its body."
  [e p]
  (if (and (seq (declared e)) (seq? p) (contains? '#{forall exists} (first p)))
    (let [[q bs body] p]
      (list q (into (vec bs) (binders e))
            (list 'writ.spec.vars/with-vars
                  (vec (interleave (qualified e) (take-nth 2 (binders e))))
                  body)))
    p))


(defn law-with-vars
  "law ranging over e's vars too, set before it runs: a guard law as it is, a law over
  runs from :in (:from-init, or :walked) with the vars where the program's runs start them."
  [e law]
  (cond (evidence/guard-law? law) law
        ;; a walked law is over runs from :in too
        (or (:from-init law) (:walked law)) (update law :prop #(with-init-vars e %))
        :else (update law :prop #(with-vars e %))))
(defn var-frame-test
  "The test that every var of e a frame's ks leaves out is as it was,
  compared as a step's frame is (writ.spec.graph/frame-test)."
  [e ks]
  (let [cap (cap-of ks)
        kept (vec (for [[sym] (declared e) :when (not (contains? cap sym))] (keyword (str sym))))]
    (when (seq kept)
      (list 'writ.spec/same (list 'select-keys 'vars__pre kept) (list 'select-keys 'vars__post kept)))))

(defn value-test
  "The fn form a recorded run holds step law item it of e to: body over the input x and the
  value v and, where e declares vars, their values as the step was entered (vars__pre, the
  vars it reads) and as it gave its outcome (vars__post), with a frame's test of the vars."
  [e it x v body]
  (if (empty? (declared e))
    (list 'fn [x v] body)
    (let [b (walk/prewalk-replace {(vars-now e) 'vars__pre} body)
          vt (when (= :changes (:kind it)) (var-frame-test e (:pred it)))]
      (list 'fn [x v 'vars__pre 'vars__post] (if vt (list 'and b vt) b)))))

(defn var-item?
  "Does step law item it read the vars of e: an ensures of four arguments, an at of two, a
  guard (`when`, or a clause of it) of three or four, or a frame of a spec with vars?"
  [e it]
  (let [n #(when (and (seq? %) (= 'fn (first %))) (count (second %)))]
    (boolean (case (:kind it)
               :ensures (= 4 (n (:pred it)))
               (:when :when-clause) (contains? #{3 4} (n (:pred it)))
               :at (some #(= 2 (n %)) (:preds it))
               :changes (seq (declared e))
               false))))

(defn may-update?
  "May step of ctx's spec update its vars: it does, or writ cannot read what it does?"
  [{:keys [e var-effects]} step]
  (boolean (when (seq (declared e))
             (let [fx (get (if var-effects @var-effects (step-effects e)) step)]
               (or (seq (:updates fx)) (:unread fx))))))

(defn shape-laws
  "`g:step:vars` of fn step of ctx's spec, closed by closure over what reaches it: a step
  that updates a var leaves every var it updates in its shape."
  [{:keys [e gname spec-ns var-effects]} step closure]
  (let [ups (set (keys (get-in (if var-effects @var-effects (step-effects e)) [step :updates])))
        shapes (into {} (declared e))]
    (when (seq ups)
      [{:name (symbol (str gname ":" step ":vars"))
        :oid (str "behaviour." gname "." step ".vars")
        :prop (closure (fn [x]
                         (call-step e step x
                                    (cons 'and (for [sym (sort ups)]
                                                 (iface/shape-test spec-ns (get shapes sym)
                                                                   (list (keyword (str sym)) 'vars__post)))))))
        :explain (str step " updates " (str/join ", " (sort ups))
                      ", and must leave each in the shape `vars` gives it")}])))

(defn handed-on
  "Law form t over what a step that calls the next in its own code hands on, the vars it
  hands on bound: those it was entered with (chained-var-problem says where they are not)."
  [e t]
  (if (seq (declared e))
    (list 'let ['vars__pre (vars-now e) 'vars__post 'vars__pre] t)
    t))

(defn walked-check
  "The check a walked law runs on each visit of its step (writ.spec.behaviour-run/visits-meet?),
  of its input in__0 and result out, body: where e has vars, also of the vars the walk kept
  as the step was entered and as it left them, a read of them now read as the first."
  [e body]
  (if (seq (declared e))
    (list 'fn ['in__0 'out 'vars__pre 'vars__post] (walk/prewalk-replace {(vars-now e) 'vars__pre} body))
    (list 'fn ['in__0 'out] body)))
