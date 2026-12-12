(ns writ.spec.behaviour-graph
  "A behaviour spec's form and its static checks: the header's
  interface, the `graph` form, the steps and the specs they nest, and
  what is wrong with a graph that needs no run to see (binding, targets,
  soundness, nesting, the step laws' steps and outcomes).
  writ.spec.behaviour reads the code and makes the laws."
  (:require [clojure.set]
            [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.lower :as l]
            [writ.arity :as arity]
            [writ.spec.surface :refer [fail! registry simple-sym? subst-var]]
            [writ.spec.calls :refer [find-cycle reachable]]
            [writ.spec.env-graph :as env]
            [writ.spec.temporal :as temporal]))

;; --- the header and the form ------------------------------------------------

(defn behaviour?
  "Is registry entry e a behaviour spec: does its header give :in or :out?"
  [e]
  (or (contains? e :in) (contains? e :out)))

(defn interface!
  "Fail unless opts' :in and :out are maps of keywords; where names the spec."
  [where opts]
  (when (and (contains? opts :in) (not (and (map? (:in opts)) (every? keyword? (keys (:in opts))))))
    (fail! where " :in takes a map of keywords to types, the input's keys, had " (pr-str (:in opts))))
  (when (and (contains? opts :out) (not (and (or (map? (:out opts)) (vector? (:out opts)))
                                             (every? keyword? (if (map? (:out opts)) (keys (:out opts)) (:out opts))))))
    (fail! where " :out takes a map of outcome keywords to shapes (nil for one writ infers),"
           " or a vector of outcome keywords (empty for runs that never end), had " (pr-str (:out opts))))
  (when (and (contains? opts :entry) (not (simple-sym? (:entry opts))))
    (fail! where " :entry names the fn that routes the graph, a symbol, had " (pr-str (:entry opts))))
  (when (and (contains? opts :depth) (not (and (int? (:depth opts)) (pos? (:depth opts)))))
    (fail! where " :depth is the most steps a run of the graph takes, a positive integer, had "
           (pr-str (:depth opts)))))

(defn header-out
  "The :out of header opts as the spec keeps it: a map of outcome
  keywords to shapes, a vector of outcomes read as a map of each to nil,
  a shape writ infers."
  [opts]
  (cond-> opts
    (vector? (:out opts)) (assoc :out (apply array-map (interleave (:out opts) (repeat nil))))))

(defn outs-of
  "Behaviour spec e's outcomes: the keys of its :out, or, where it gives
  none, the outcome keywords its edges reach, in the order they are first
  reached."
  [e]
  (if (seq (:out e))
    (vec (keys (:out e)))
    (vec (distinct (for [[_ edges] (:behaviour-graph e), [_ t] (sort-by (comp str key) edges)
                         :when (keyword? t)]
                     t)))))

;; --- steps at once: all, any and join -----------------------------------------------
;;
;; `(all a b ...)` as an edge's target starts each step on the value the
;; edge passes on, and the join that names them waits for all of them.
;; `(any a b ...)` starts them and goes on with the first to finish, by
;; that step's own edges.  `(join a b ...)` is a step with no code: its
;; input is the results of the steps it names, and its outcome is theirs
;; combined, :ok when every one is :ok and else the first other outcome,
;; in the order it names them, or as its combination gives,
;; `(join [a b] {:ok [:ok :ok], :partial [:ok :error]})`.  It is kept in
;; the graph as a step named by its steps joined with &, `a&b`, and each
;; step it joins as a step whose every outcome leads to it.

(defn fork?
  "Is edge target t a fork, (all ...) or (any ...)?"
  [t]
  (and (seq? t) (contains? '#{all any} (first t))))

(defn join-step?
  "Is step s a join, named by the steps it joins with &?"
  [s]
  (and (symbol? s) (str/includes? (name s) "&")))

(defn targets
  "The steps edge target t leads to: itself, a fork's branches, none for
  an outcome of the spec."
  [t]
  (cond (fork? t) (vec (rest t)) (symbol? t) [t] :else []))

(defn join-name
  "The step a join of members is kept as: their names joined with &."
  [members]
  (symbol (str/join "&" members)))

(defn join-shown
  "Join step j as the spec writes it, (join a b)."
  [e j]
  (let [{:keys [members combine]} (get-in e [:behaviour-joins j])]
    (if combine
      (str "(join " (pr-str (vec members)) " ...)")
      (pr-str (cons 'join members)))))

(defn- join-form? [x]
  (and (seq? x) (= 'join (first x))))

(defn- fork! [t]
  (let [bs (rest t)]
    (when (< (count bs) 2)
      (fail! "`graph`: `" (pr-str t) "` starts two steps or more, each a fn's name"))
    (doseq [b bs]
      (when-not (simple-sym? b)
        (fail! "`graph`: `" (pr-str t) "`: a step it starts is a fn's name, had " (pr-str b))))
    (when-let [d (first (for [[b c] (frequencies bs) :when (> c 1)] b))]
      (fail! "`graph`: `" (pr-str t) "` names `" d "` twice"))))

(defn- combination!
  "{outcome #{[o ...]}} of join form x's combination c, of n steps, each
  given as a vector or a set of vectors; fail when it is not one."
  [x c n]
  (when-not (and (map? c) (seq c) (every? keyword? (keys c)))
    (fail! "`graph`: `" (pr-str x) "` gives its combination as a map of its outcomes to the steps' "
           "outcomes, {:ok [:ok :ok], :partial [:ok :error]}, had " (pr-str c)))
  (into {} (for [[o v] c
                 :let [vs (if (set? v) v #{v})]]
             (do (doseq [w vs]
                   (when-not (and (vector? w) (every? #(or (keyword? %) (= '_ %)) w))
                     (fail! "`graph`: `(join " (pr-str (second x)) " ...)`: " o " is given by a vector of"
                            " the steps' outcomes, a keyword or _ for each, had " (pr-str w)))
                   (when (not= n (count w))
                     (fail! "`graph`: `(join " (pr-str (second x)) " ...)`: " o " is " (pr-str w)
                            ", but the join has " n " steps")))
                 [o vs]))))

(defn- combination-cols!
  "The outcomes each step of a join gives by its combination comb, one
  set per step, failing where comb and the join's edges disagree, or
  where a combination of the steps' outcomes is left out or given twice."
  [shown members comb edges]
  (let [cols (vec (for [i (range (count members))]
                    (set (for [vs (vals comb), w vs :let [o (nth w i)] :when (keyword? o)] o))))
        combos (reduce (fn [acc c] (for [xs acc, o (sort c)] (conj xs o))) [[]] cols)
        fits? (fn [w combo] (every? true? (map #(or (= '_ %1) (= %1 %2)) w combo)))]
    (doseq [o (sort (keys edges)) :when (not (contains? comb o))]
      (fail! "`graph`: `" shown "` maps " o ", which its combination does not give"))
    (doseq [o (sort (keys comb)) :when (not (contains? edges o))]
      (fail! "`graph`: `" shown "` gives " o " by its combination, but maps it nowhere"))
    (doseq [[i c] (map-indexed vector cols) :when (empty? c)]
      (fail! "`graph`: `" shown "` names no outcome of `" (nth members i) "`"))
    (when (> (count combos) 4096)
      (fail! "`graph`: `" shown "` has more than 4096 combinations of its steps' outcomes"))
    (doseq [combo combos
            :let [os (sort (for [[o vs] comb :when (some #(fits? % combo) vs)] o))]]
      (when (empty? os)
        (fail! "`graph`: `" shown "` leaves out " (pr-str combo) ", a combination of the outcomes its steps give"))
      (when (next os)
        (fail! "`graph`: `" shown "`: " (pr-str combo) " is both " (first os) " and " (second os))))
    cols))

(defn- members!
  "Fail unless members, of the join shown as shown, are two fns' names or
  more, none twice."
  [x shown members vector-form?]
  (when (or (< (count members) 2) (and vector-form? (not= 3 (count x))))
    (fail! "`graph`: `" (pr-str x) "` joins two steps or more: (join a b), or (join [a b] combination)"))
  (doseq [m members]
    (when-not (and (simple-sym? m) (not (str/includes? (name m) ".")))
      (fail! "`graph`: `" shown "`: a step it joins is a fn's name, had " (pr-str m))))
  (when-let [d (first (for [[m c] (frequencies members) :when (> c 1)] m))]
    (fail! "`graph`: `" shown "` names `" d "` twice")))

(defn- parse-join
  "{:name :members :combine :outcomes [#{o} per member]} of join form x,
  whose outcome map is edges."
  [x edges]
  (let [[_ a & more] x
        [members combine] (if (vector? a) [a (first more)] [(cons a more) nil])
        members (vec members)
        shown (if (vector? a) (str "(join " (pr-str a) " ...)") (pr-str x))
        _ (members! x shown members (vector? a))
        comb (when combine (combination! x combine (count members)))]
    (cond
      comb {:name (join-name members) :members members :combine comb
            :outcomes (combination-cols! shown members comb edges)}
      (not (contains? edges :ok))
      (fail! "`graph`: `" shown "` gives :ok when every step it joins gives :ok, so it maps :ok;"
             " give its combination, (join [a b] {:ok [:ok :ok], ...}), for other outcomes")
      :else {:name (join-name members) :members members :combine nil
             :outcomes (vec (repeat (count members) (set (keys edges))))})))

(defn joined-by
  "The join of e that step s is a step of, or nil."
  [e s]
  (first (for [[j {:keys [members]}] (:behaviour-joins e) :when (some #{s} members)] j)))

(declare region pred-fn-form)

(defn fork-of
  "{:from :o :branches [[branch member] ..]} of the `all` of e whose
  branches join join j, each branch with the step of j it reaches."
  [e j]
  (let [graph (into {} (:behaviour-graph e))
        ms (get-in e [:behaviour-joins j :members])]
    (first (for [[s edges] (:behaviour-graph e)
                 [o t] (sort-by (comp str key) edges)
                 :when (and (fork? t) (= 'all (first t)))
                 :let [bs (for [m ms] (first (filter #(contains? (:steps (region graph %)) m) (rest t))))]
                 :when (every? some? bs)]
             {:from s :o o :branches (mapv vector bs ms)}))))

(defn combined
  "The outcome join j of e gives when its steps give outcomes os, in its
  order: its combination's, or :ok when each is :ok and else the first
  other; nil when it gives none."
  [e j os]
  (let [{:keys [combine]} (get-in e [:behaviour-joins j])]
    (if combine
      (first (for [[o vs] (sort-by (comp str key) combine)
                   w vs
                   :when (every? true? (map #(or (= '_ %1) (= %1 %2)) w os))]
               o))
      (or (first (remove #(= :ok %) os)) :ok))))

(defn- target-ok? [t]
  (or (keyword? t) (simple-sym? t)))

(defn- edges!
  "Fail unless edges is step's map of outcome keywords to targets."
  [step edges]
  (when-not (and (map? edges) (seq edges))
    (fail! "`graph`: `" step "` maps its outcomes to targets, {:ok next-step, :bad :error}, had "
           (pr-str edges)))
  (doseq [[o t] edges]
    (when-not (or (keyword? o) (simple-sym? o))
      (fail! "`graph`: `" step "` names an outcome by a keyword, or a state by its type, had "
             (pr-str o)))
    (if (fork? t)
      (fork! t)
      (when-not (target-ok? t)
        (fail! "`graph`: `" step "` sends " o " to " (pr-str t)
               ", which is neither a step nor an outcome keyword")))))

(defn- entry!
  "Fail unless [step edges] is an entry of a `graph`."
  [[step edges]]
  (when-not (or (simple-sym? step) (join-form? step))
    (fail! "`graph`: a step is a fn's name, a spec's namespace or a join, (join a b), had "
           (pr-str step)))
  (edges! (if (join-form? step) (pr-str step) step) edges))

(defn- joined-once!
  "Fail if a step a join of js names has edges of its own in raw, or two
  joins name it."
  [raw js]
  (let [own (set (for [[step] raw :when (simple-sym? step)] step))]
    (doseq [[x {:keys [members]}] js, m members :when (contains? own m)]
      (fail! "`graph`: `" m "` is joined by `" (pr-str x) "`, which takes its outcomes;"
             " a step a join names has no edges of its own"))
    (when-let [d (first (for [[m c] (frequencies (mapcat (comp :members second) js)) :when (> c 1)] m))]
      (fail! "`graph`: `" d "` is joined twice; a step is joined by one join"))))

(defn parse
  "A behaviour `graph` form's entries as [pairs joins]: pairs
  [[step {outcome target}] ...], in order, the first the entry, each
  join a step named by its steps joined with & (join-name) and each step
  it joins one whose every outcome leads to it, placed before it; joins
  {join {:members [..] :combine {o #{[o ..]}} or nil}}."
  [entries]
  (when (or (empty? entries) (odd? (count entries)))
    (fail! "`graph` takes a step and its outcome map, then the next: "
           "(graph parse {:ok check, :bad :error} check {:ok :done}), had "
           (pr-str (cons 'graph entries))))
  (let [raw (mapv vec (partition 2 entries))
        _ (run! entry! raw)
        js (for [[step edges] raw :when (join-form? step)] [step (parse-join step edges)])
        _ (joined-once! raw js)
        pairs (vec (mapcat (fn [[step edges]]
                             (if (join-form? step)
                               (let [{:keys [name members outcomes]} (parse-join step edges)]
                                 (concat (for [[m os] (map vector members outcomes)]
                                           [m (into (sorted-map) (for [o os] [o name]))])
                                         [[name edges]]))
                               [[step edges]]))
                           raw))]
    (when-let [d (first (for [[s c] (frequencies (map first pairs)) :when (> c 1)] s))]
      (fail! "`graph`: `" d "` is given twice; a step's outcomes go in one map"))
    [pairs (into {} (for [[_ {:keys [name members combine]}] js]
                      [name {:members members :combine combine}]))]))

(defn parse-graph
  "The entries of a behaviour `graph` form as [[step {outcome target}] ...],
  in order; the first is the entry (parse)."
  [entries]
  (first (parse entries)))

;; --- steps and the specs they nest ---------------------------------------------

(defn nested?
  "Does step name another spec, by a namespace (a name with a dot)?"
  [step]
  (str/includes? (name step) "."))

(defn- own-spec
  "The namespace a nested step's spec lives in: its target's name with -spec."
  [ns-sym]
  (symbol (str ns-sym "-spec")))

(defn- missing-ns?
  "Is ex the error of requiring ns-sym when no file holds it, and not
  one raised loading its file?"
  [ex ns-sym]
  (let [path (-> (str ns-sym) (str/replace "-" "_") (str/replace "." "/"))]
    (boolean (some-> (ex-message ex) (str/includes? (str "Could not locate " path "."))))))

(defn- resolve-spec
  "{:found [spec-ns entry]} or {:problem msg} for the behaviour spec of
  ns-sym. Only ns-sym-spec counts, loaded first if it is not: the specs
  of ns-sym already loaded elsewhere are named in the refusal, never
  taken, so the answer does not depend on what this process loaded."
  [ns-sym]
  (let [own (own-spec ns-sym)
        load-error (when-not (contains? @registry own)
                     (try (require own) nil
                          (catch Throwable ex (when-not (missing-ns? ex own) ex))))
        e (get @registry own)
        others (sort (for [[k x] @registry :when (and (not= k own) (behaviour? x) (= ns-sym (:target x)))] k))
        why (str "no behaviour spec has `" ns-sym "` as its target")]
    (cond
      (and (behaviour? e) (= ns-sym (:target e))) {:found [own e]}
      load-error {:problem (str why ": " own " fails to load: "
                                (str/join ": " (keep ex-message (take-while some? (iterate ex-cause load-error)))))}
      (and e (not= ns-sym (:target e))) {:problem (str why ": " own " is the spec of " (:target e) ", not of " ns-sym)}
      e {:problem (str why ": " own " gives no :in or :out, so it is no behaviour spec")}
      (seq others) {:problem (str why ": writ reads it from " own ", which is not on the source roots;"
                                  " it takes no other spec of " ns-sym " in its place, and these are loaded: "
                                  (str/join ", " others))}
      :else {:problem (str why ": writ reads it from " own ", which is not on the source roots")})))

(defn spec-of
  "[spec-ns entry] of the behaviour spec of ns-sym, a nested step: the
  one in ns-sym-spec, loaded if it is not yet; nil when that is not a
  behaviour spec of ns-sym (spec-problem says why). No other spec of
  ns-sym is taken, so the answer does not depend on load order."
  [ns-sym]
  (:found (resolve-spec ns-sym)))

(defn spec-problem
  "Why spec-of finds no spec for ns-sym, naming the specs of ns-sym that
  are loaded under another name; nil when it finds one."
  [ns-sym]
  (:problem (resolve-spec ns-sym)))

(defn graph-name
  "The short name of a spec's graph, for its laws: its target's last part."
  [e]
  (symbol (last (str/split (str (:target e)) #"\."))))

(defn step-fns
  "The fns of the target the graph's steps name."
  [e]
  (let [waits (env/wait-steps e)]
    (set (remove #(or (nested? %) (join-step? %) (contains? waits %)) (map first (:behaviour-graph e))))))

;; --- step mappings: a step the code does under another name ------------------

(defn step-states
  "step -> (fn [s] test), each step spec e names by a state of the
  program, a predicate the header's :step fn's values are read by."
  [e]
  (into {} (:behaviour-step-states e)))

(defn step-maps
  "step -> [f ...], the fns spec e's `step` forms say do each step, the
  first given the step's input and each the one before's result; a step
  named by a state is the header's :step fn."
  [e]
  (merge (into {} (:behaviour-step-maps e))
         (when-let [f (:step e)] (into {} (for [[s] (:behaviour-step-states e)] [s [f]])))))

(defn state-outcomes
  "step -> {outcome pred} for each step named by a state: an edge to a
  step that is a state is taken when the result is in it, and one edge
  to an outcome in :out when the result is in none of the graph's
  states.  Several edges to :out are told apart by `outcomes`."
  [e]
  (let [states (step-states e)
        none (fn [] (list 'fn '[s__r]
                          (list 'not (cons 'or (for [[_ [_ [b] body]] (sort-by (comp str key) states)]
                                                 (subst-var body b 's__r))))))]
    (into {} (for [[step edges] (:behaviour-graph e)
                   :when (contains? states step)
                   :let [outs (filter #(keyword? (val %)) edges)]]
               [step (into {} (concat
                                (for [[o t] edges :when (contains? states t)] [o (get states t)])
                                (when (= 1 (count outs)) [[(key (first outs)) (none)]])))]))))

(defn mapped-call
  "The call that does mapped step `step` of e on form x, (g (f x)); nil
  for a step mapped to nothing."
  [e step x]
  (when-let [fs (get (step-maps e) step)]
    (reduce (fn [acc f] (list f acc)) x fs)))

(defn- fn-ref?
  "Is ast node n of target's code a reference to fn f, a target fn by its
  simple name or another's by its qualified one, through the target's
  aliases?"
  [target n f]
  (and (map? n) (= :ref (:op n)) (symbol? (:name n))
       (or (= f (:name n))
           (and (namespace (:name n)) (namespace f)
                (let [v (try (ns-resolve target (:name n)) (catch Throwable _ nil))
                      m (when (var? v) (meta v))]
                  (and m (= f (symbol (str (ns-name (:ns m))) (str (:name m))))))))))

(defn- mapped-node
  "Ast node n read as a call of a mapped step: the call of its fns, nested
  as the mapping chains them, becomes a call of the step."
  [target maps n]
  (or (some (fn [[step fs]]
              (letfn [(match [n fs]
                        ;; (g (f x)): the last fn applied to the chain of the others
                        (when (and (map? n) (= :invoke (:op n)) (= 1 (count (:args n)))
                                   (fn-ref? target (:fn n) (peek fs)))
                          (if (= 1 (count fs))
                            (first (:args n))
                            (match (first (:args n)) (pop fs)))))]
                (when-let [x (match n (vec fs))]
                  {:op :invoke :fn {:op :ref :name step} :args [x]})))
            maps)
      n))

(defn with-step-maps
  "defns, e's target's lowered defns, with each mapped step as a defn of
  its own, (fn [s] (g (f s))), and each call of its fns, as the mapping
  chains them, read as a call of the step; so the outcomes, the routing
  and the laws read a mapped step as they read a fn step."
  [e defns]
  (let [maps (step-maps e)]
    (if (empty? maps)
      defns
      ;; a step named by a state shares its fn with the others: a call
      ;; of it is no one step's, so the calls are left as they are
      (merge (walk/postwalk #(mapped-node (:target e) (apply dissoc maps (keys (step-states e))) %) defns)
             (into {} (for [[step _] maps
                            :let [ast (l/lower (list 'fn '[in__s] (mapped-call e step 'in__s)))]]
                        [step {:params (:params ast) :body (:body ast)}]))))))

(defn with-mapped-calls
  "Law form p with each call of a mapped step of e made the call of its
  fns, and the step's name elsewhere the fn that makes it, so the law
  runs and is proved over the code."
  [e p]
  (let [maps (step-maps e)]
    (if (empty? maps)
      p
      (letfn [(walk* [x]
                (cond
                  (and (seq? x) (= 'quote (first x))) x
                  (and (seq? x) (contains? maps (first x)) (= 2 (count x)))
                  (mapped-call e (first x) (walk* (second x)))
                  (seq? x) (with-meta (apply list (map walk* x)) (meta x))
                  (vector? x) (mapv walk* x)
                  (map? x) (into {} (map (fn [[k v]] [(walk* k) (walk* v)]) x))
                  (and (symbol? x) (contains? maps x)) (list 'fn '[in__s] (mapped-call e x 'in__s))
                  :else x))]
        (walk* p)))))

;; --- static checks ----------------------------------------------------------------

(defn- defines? [defns step]
  (or (contains? defns step) (contains? defns (arity/arity-name step 1))))

(defn- mapped-step-error
  "Why step, which a `step` form maps to fns fs, is not bound: the target
  defines the step itself, or one of fs is not there."
  [e defns step fs]
  (if (defines? defns step)
    (str "step `" step "`: `" (:target e) "` defines `" step "`, so the step is that fn;"
         " a `step` form maps a step only to fns of other names")
    (first (for [f fs
                 :when (if (namespace f)
                         (nil? (try (find-var f) (catch Throwable _ nil)))
                         (not (contains? defns f)))]
             (str "step `" step "` is done by `" f "`, which "
                  (if (namespace f) "is no var" (str "`" (:target e) "` does not define")))))))

(defn- binding-errors
  "A step names no fn of the target, nor a behaviour spec."
  [e defns]
  (for [[step] (:behaviour-graph e)
        :when (not (join-step? step))
        :when (not (env/wait-step? e step))
        :let [fs (get (step-maps e) step)
              err (cond
                    (nested? step) (when-let [p (spec-problem step)] (str "step `" step "`: " p))
                    fs (mapped-step-error e defns step fs)
                    (not (defines? defns step)) (str "step `" step "`: `" (:target e) "` defines no fn `" step "`"))]
        :when err]
    err))

(defn- target-errors
  "An edge to something that is neither a step nor an outcome in :out."
  [e]
  (let [steps (set (map first (:behaviour-graph e)))
        outs (set (outs-of e))]
    (for [[step edges] (concat (:behaviour-graph e) (env/extra-edges e)), [o t] edges
          t (if (fork? t) (targets t) [t])
          :let [err (cond
                      (keyword? t) (when-not (contains? outs t)
                                     (str "step `" step "` sends " o " to " t ", which is not an outcome in :out"))
                      (not (contains? steps t))
                      (str "step `" step "` sends " o " to `" t "`, which is neither a step nor an outcome in :out"))]
          :when err]
      err)))

(defn edge-list
  "The edges of e's graph as [step outcome target], a fork's once per
  step it starts."
  [e]
  (vec (for [[step edges] (concat (:behaviour-graph e) (env/extra-edges e))
             [o t] edges, t (if (fork? t) (targets t) [t])]
         [step o t])))

(defn- out-errors
  "An outcome in :out that no edge reaches."
  [e]
  (let [reached (set (map #(nth % 2) (edge-list e)))]
    (for [o (sort (keys (:out e))) :when (not (contains? reached o))]
      (str "no edge reaches " o ", an outcome in :out"))))

(defn- soundness-errors
  "A step the first step never leads to, or one from which no outcome of
  the spec can be reached."
  [e]
  (let [es (edge-list e)
        steps (map first (:behaviour-graph e))
        entry (first steps)
        from-entry (reachable es entry)
        outs (set (outs-of e))]
    (concat
      (for [s steps :when (not (contains? from-entry s))]
        (str "step `" s "` cannot be reached from `" entry "`, the first step"))
      (for [s steps
            :when (not (env/reactive? e))
            :when (and (contains? from-entry s) (not-any? outs (reachable es s)))]
        (str "from step `" s "` no outcome in :out can be reached"
             (when-let [c (find-cycle es s)] (str ": it loops " (str/join " -> " c))))))))

(defn- nested-specs
  "[target entry] for each spec the graph of spec entry e, of target t,
  nests; e itself where it names t."
  [t e]
  (for [step (map first (:behaviour-graph e))
        :when (nested? step)
        :let [found (if (= step t) [step e] (some->> (spec-of step) second (vector step)))]
        :when found]
    found))

(defn- spec-edges
  "[from nil to] for each spec the spec of target t nests, and theirs."
  [t e]
  (loop [todo [[t e]] seen #{} acc []]
    (if-let [[t e] (first todo)]
      (if (contains? seen t)
        (recur (rest todo) seen acc)
        (recur (concat (rest todo) (nested-specs t e))
               (conj seen t)
               (into acc (for [s (map first (:behaviour-graph e)) :when (nested? s)] [t nil s]))))
      acc)))

(defn- nesting-errors
  "A spec that contains itself, directly or through other specs."
  [e]
  (when-let [c (find-cycle (spec-edges (:target e) e) (:target e))]
    [(str "`" (first c) "` contains itself: " (str/join " -> " c))]))

(defn- nested-outcome-errors
  "A nested step whose edges' outcomes are not exactly its spec's :out keys."
  [e]
  (for [[step edges] (:behaviour-graph e)
        :when (nested? step)
        :let [[_ ie] (spec-of step)]
        :when ie
        :let [outs (set (outs-of ie))
              shown (str/join ", " (sort outs))]
        err (concat
              (for [o (sort (keys edges)) :when (not (contains? outs o))]
                (str "step `" step "` maps " o ", which is not an outcome of `" step "` (" shown ")"))
              (for [o (sort outs) :when (not (contains? edges o))]
                (str "step `" step "` leaves out " o ", an outcome of `" step "`")))]
    err))

;; proper completion: every step `all` starts reaches its join

(defn- forks
  "Each fork of e's graph: {:from :o :t :kind :branches}."
  [e]
  (for [[s edges] (:behaviour-graph e), [o t] (sort-by (comp str key) edges) :when (fork? t)]
    {:from s :o o :t t :kind (first t) :branches (vec (rest t))}))

(defn region
  "The steps of branch b: those b leads to before a join, b among them,
  as {:steps #{..} :escapes [[step o out]] :forks [[step t]] :joins
  {join #{member}}}, given graph."
  [graph b]
  (loop [todo [b] acc {:steps #{} :escapes [] :forks [] :joins {}}]
    (if-let [x (first todo)]
      (if (or (contains? (:steps acc) x) (not (contains? graph x)))
        (recur (rest todo) acc)
        (let [es (sort-by (comp str key) (get graph x))
              acc (reduce (fn [acc [o t]]
                            (cond (keyword? t) (update acc :escapes conj [x o t])
                                  (fork? t) (update acc :forks conj [x t])
                                  (join-step? t) (update-in acc [:joins t] (fnil conj #{}) x)
                                  :else acc))
                          (update acc :steps conj x) es)]
          (recur (concat (rest todo) (for [[_ t] es :when (and (symbol? t) (not (join-step? t)))] t)) acc)))
      acc)))

(defn- join-errors
  "What is wrong with the joins of e: one that joins what `any` starts,
  one no `all` starts, and a step leading to a join it is not named by."
  [e graph es fs]
  (let [joins (sort-by (comp str key) (:behaviour-joins e))
        shown #(join-shown e %)
        started-by? (fn [kind ok?] (some (fn [f] (and (= kind (:kind f)) (some ok? (:branches f)))) fs))]
    (concat
      (for [{:keys [kind t branches]} fs :when (= 'any kind)
            b branches
            [j {:keys [members]}] joins
            :when (some #{b} members)]
        (str "`" (shown j) "` joins `" b "`, which `" (pr-str t) "` starts; any continues with the first"
             " step to finish, and only all is joined"))
      (for [[j {:keys [members]}] joins
            :when (not (started-by? 'all #(contains? (get-in (region graph %) [:joins j]) (first members))))
            :when (not (started-by? 'any (set members)))]
        (str "`" (shown j) "` joins steps no `(all ...)` starts"))
      (for [[s _ t] es :when (and (join-step? t) (not (some #{s} (get-in (:behaviour-joins e) [t :members]))))]
        (str "step `" s "` leads to `" (shown t) "`, but only the steps a join names lead to it")))))

(defn- branch-errors
  "What is wrong inside the branches of fork f, each with its region rs:
  steps at once, a nested spec under all, and a step entered from
  outside its branch."
  [es {:keys [from o kind]} where brs]
  (concat
    (for [[b r] brs, [x t'] (:forks r)]
      (str "`" (pr-str t') "` starts steps at once inside " (where b) ", from `" x
           "`; a branch runs one step at a time"))
    (when (= 'all kind)
      (for [[b r] brs, x (sort (:steps r)) :when (nested? x)]
        (str "step `" x "`, on " (where b) ", is a spec; a branch of all runs fns of the target")))
    (for [[b r] brs
          x (sort (:steps r))
          [p po q] es
          :when (and (= q x) (not (contains? (:steps r) p)) (not (and (= p from) (= po o) (= x b))))]
      (str "step `" x "` is on " (where b) ", but `" p "` leads to it from outside the branch"))))

(defn- member-errors
  "What is wrong with which steps of join j the branches brs of all t
  reach: a branch reaching two, a step none reaches, two reaching one."
  [e j t where brs]
  (let [shown #(join-shown e %)
        reached (map (fn [[b r]] [b (get-in r [:joins j])]) brs)]
    (concat
      (for [[b ms] reached :when (next ms)]
        (str (where b) " reaches " (str/join " and " (map #(str "`" % "`") (sort ms)))
             ", each a step of `" (shown j) "`; a branch reaches one"))
      (for [m (get-in e [:behaviour-joins j :members]) :when (not-any? #(contains? (second %) m) reached)]
        (str "`" (shown j) "` joins `" m "`, which no branch of `" (pr-str t) "` reaches"))
      (for [[i [b1 m1]] (map-indexed vector reached)
            [b2 m2] (drop (inc i) reached)
            :when (seq (clojure.set/intersection m1 m2))]
        (str "the branches `" (pr-str t) "` starts at `" b1 "` and `" b2 "` reach the same step of `"
             (shown j) "`; each reaches its own")))))

(defn- completion-errors
  "Whether every branch brs of all t runs to one join: none ends the run
  or loops short of it, and all reach the same join."
  [e es t where brs]
  (let [js (distinct (mapcat (comp keys :joins second) brs))]
    (concat
      (for [[b r] brs, [x o out] (:escapes r)
            :when (not (contains? (:behaviour-joins e) x))]
        (str "step `" x "`, on " (where b) ", sends " o " to " out "; every branch must reach its join"))
      (for [[b r] brs, x (sort (:steps r)) :when (not-any? join-step? (reachable es x))]
        (str (where b) " reaches no join from `" x "`"
             (when-let [c (find-cycle es x)] (str ": it loops " (str/join " -> " c)))))
      (cond
        (next js) [(str "the branches of `" (pr-str t) "` reach different joins, "
                        (str/join " and " (map #(str "`" (join-shown e %) "`") (sort-by str js)))
                        "; the steps all starts are joined by one")]
        (seq js) (member-errors e (first js) t where brs)))))

(defn concurrency-errors
  "What is wrong with the steps e's graph runs at once: a branch of
  `all` that ends the run, or never reaches its join, or reaches another
  join than its fellows; a step on a branch reached from outside it; a
  join no `all` starts, or one that joins what `any` starts; steps at
  once inside a branch."
  [e]
  (let [graph (into {} (:behaviour-graph e))
        es (edge-list e)
        fs (forks e)]
    (concat
      (join-errors e graph es fs)
      (for [{:keys [t branches kind] :as f} fs
            :let [brs (map (fn [b] [b (region graph b)]) branches)
                  where #(str "the branch `" (pr-str t) "` starts at `" % "`")]
            err (concat (branch-errors es f where brs)
                        (when (= 'all kind) (completion-errors e es t where brs)))]
        err))))

(defn- input-errors
  "A first step with nothing to say what it takes."
  [e]
  (let [entry (ffirst (:behaviour-graph e))]
    (when (and (not (contains? e :in)) (not (nested? entry))
               (not= 1 (count (:params (get (:anns e) entry)))))
      [(str "the first step `" entry "` takes the spec's input, but the spec gives no :in"
            " and no ann of one argument says what it is")])))

(defn- step-law-errors
  "A step law (`ensures`, `when`, `changes`, `at`) of no step, given twice,
  naming an outcome the step lacks, or a guard or frame on a nested spec,
  whose are its own."
  [e]
  (let [graph (into {} (:behaviour-graph e))
        entry (ffirst (:behaviour-graph e))
        sls (:behaviour-step-laws e)]
    (concat
      (for [{:keys [kind step]} sls
            :when (and (= :at kind) (= entry step) (not-any? #(= entry %) (mapcat targets (mapcat vals (vals graph)))))]
        (str "`at " step "`: `" step "` is the first step, and what reaches it is the spec's input, "
             "which no code makes; say it in :in instead"))
      (for [[[k st] c] (frequencies (map (juxt :kind :step) sls)) :when (> c 1)]
        (str "`" (name k) " " (if (= :all st) "" st) "` is given twice; a step's go in one form"))
      (for [{:keys [kind step by]} sls
            :when (not= :all step)
            :let [where (str "`" (name kind) " " step "`")
                  edges (get graph step)]
            err (cond
                  (nil? edges) [(str where ": the graph has no step `" step "`")]
                  (join-step? step) [(str where ": `" step "` is a join, which has no code; say it of the steps it joins"
                                          " or of the step after it")]
                  (and (nested? step) (contains? #{:when :changes} kind))
                  [(str where ": `" step "` is a spec, so its "
                        (if (= :when kind) "guards are" "frame is") " said in it, not here")]
                  :else (for [o (sort (keys by)) :when (not (contains? edges o))]
                          (str where " gives " o ", which is not an outcome of the step in the graph")))]
        err))))

(defn passes-of
  "{[step outcome] (fn [v] ..)} of e's `passes` forms: what each such
  edge passes on, a fn of the step's value."
  [e]
  (into {} (for [[st fs] (:behaviour-passes e), [o f] fs] [[st o] f])))

(defn passing
  "Form for what edge (step, o) of e passes on, v the form of the step's
  value: (f v) where `passes` gives f, else v."
  [e step o v]
  (if-let [f (get (passes-of e) [step o])]
    (pred-fn-form f v)
    v))

(defn- passes-errors
  "A `passes` of no fn step's outcome, given twice, or on an edge to a
  join, whose steps hand it their values as they are."
  [e]
  (let [graph (into {} (:behaviour-graph e))
        sts (map first (:behaviour-passes e))]
    (concat
      (for [[st c] (frequencies sts) :when (> c 1)]
        (str "`passes " st "` is given twice; a step's go in one form"))
      (for [[st fs] (:behaviour-passes e)
            :let [where (str "`passes " st "`")
                  edges (get graph st)]
            err (cond
                  (nil? edges) [(str where ": the graph has no step `" st "`")]
                  (join-step? st) [(str where ": `" st "` is a join, which passes on what its combination says")]
                  (nested? st) [(str where ": `" st "` is a spec, so what it passes on is its :out's; say it in it")]
                  :else (for [o (sort (keys fs))]
                          (cond (not (contains? edges o))
                                (str where " gives " o ", which is not an outcome of the step in the graph")
                                (join-step? (get edges o))
                                (str where ": " st "'s " o " goes to the join " (join-shown e (get edges o))
                                     ", which is given each step's value as it is"))))
            :when err]
        err))))

(defn pattern-names
  "[name pattern] for each temporal pattern of e (writ.spec.temporal/names)."
  [e]
  (temporal/names (graph-name e) (:behaviour-patterns e)))

(defn pattern-analysis
  "Pattern p of e over its graph alone (writ.spec.temporal/analyze)."
  [e p]
  (let [waits (env/wait-steps e)]
    (temporal/analyze p (env/full-graph e) (ffirst (:behaviour-graph e))
                      #(not (or (nested? %) (contains? waits %)))
                      {:joins (:behaviour-joins e) :combine #(combined e %1 %2)
                       ;; an event's edge is the environment's: no edge law says it is taken
                       :env (set (map (fn [[s o]] [s o]) (env/env-edges e)))})))

(defn pattern-errors
  "A pattern naming what the graph lacks, or one the graph breaks."
  [e]
  (temporal/static-errors (pattern-names e) (env/full-graph e) (set (outs-of e))
                          #(pattern-analysis e %)))

(defn- joined-steps
  "The joins of e and the steps they join: steps that run at once."
  [e]
  (set (concat (keys (:behaviour-joins e)) (mapcat :members (vals (:behaviour-joins e))))))

(defn shape-errors
  "What is wrong with behaviour spec e's graph that needs no code to see:
  its edges' targets, the outcomes in :out no edge reaches, soundness,
  nesting, the first step's input."
  [e]
  (concat (target-errors e)
          (out-errors e)
          (soundness-errors e)
          (concurrency-errors e)
          (nesting-errors e)
          (nested-outcome-errors e)
          (input-errors e)
          (passes-errors e)
          (env/env-errors e (joined-steps e))))

(defn graph-errors
  "What is wrong with behaviour spec e's graph, given the target's defns,
  each a short message naming the step and the problem."
  [e defns]
  (when (:behaviour-graph e)
    (vec (concat (binding-errors e defns)
                 (target-errors e)
                 (out-errors e)
                 (soundness-errors e)
                 (concurrency-errors e)
                 (nesting-errors e)
                 (nested-outcome-errors e)
                 (input-errors e)
                 (step-law-errors e)
                 (passes-errors e)
                 (env/env-errors e (joined-steps e))
                 (pattern-errors e)))))

;; --- outcomes given by the spec ---------------------------------------------------

(defn ctor-of
  "The data constructor named for outcome o: :NotFound for :not-found."
  [o]
  (keyword (apply str (map str/capitalize (str/split (name o) #"-")))))

(defn pred-fn-form
  "Predicate p, a (fn [x] body) or a spec fn's name, as a form of out."
  [p out]
  (if (and (seq? p) (contains? '#{fn fn*} (first p)) (vector? (second p)) (= 1 (count (second p))))
    (subst-var (nth p 2) (first (second p)) out)
    (list p out)))

(defn outcomes-given
  "step -> {outcome pred} from the spec's `outcomes` forms."
  [e]
  (into {} (:behaviour-outcomes e)))

(defn predicates
  "step -> {outcome pred} for each step whose outcome is read by
  predicates on its result: one with `outcomes`, or one with a state,
  a refinement's name, among its outcomes, whose predicate is the
  refinement's.  refs is the spec's refinements by name."
  [e refs]
  (let [given (merge-with merge (state-outcomes e) (outcomes-given e))]
    (into {} (for [[step edges] (:behaviour-graph e)
                   :let [states (for [o (keys edges) :when (symbol? o) :let [r (get refs o)] :when r]
                                  [o (list 'fn [(:var r)] (:pred r))])]
                   :when (or (contains? given step) (some symbol? (keys edges)))]
               [step (merge (into {} states) (get given step))]))))

(defn- state-step-errors
  "A step named by a state that is also mapped, an edge from one to a
  step that is no state, and its edges to :out that `outcomes` must tell
  apart."
  [e]
  (let [states (step-states e)
        given (outcomes-given e)]
    (concat
      (for [s (keys states) :when (contains? (into {} (:behaviour-step-maps e)) s)]
        (str "step `" s "` is named by a state and mapped to fns; a step is one or the other"))
      (for [[step edges] (:behaviour-graph e)
            :when (contains? states step)
            [o t] (sort-by (comp str key) edges)
            :when (not (contains? (get given step) o))
            :let [err (cond
                        (and (symbol? t) (not (contains? states t)))
                        (str "step `" step "` is a state, so its edge " o " leads to a state, read by its predicate,"
                             " or an outcome in :out; `" t "` is neither")
                        (and (keyword? t) (< 1 (count (filter #(keyword? (val %)) edges))))
                        (str "step `" step "` is a state with more than one edge to :out; say which result takes "
                             o ": (outcomes " step " {" o " pred})"))]
            :when err]
        err))))

(defn outcomes-form-errors
  "An `outcomes` of no step, of a nested spec, given twice, or whose
  outcomes are not the step's."
  [e]
  (let [graph (into {} (:behaviour-graph e))]
    (concat
      (for [[s c] (frequencies (map first (:behaviour-outcomes e))) :when (> c 1)]
        (str "`outcomes " s "` is given twice; a step's predicates go in one map"))
      (for [[step preds] (:behaviour-outcomes e)
            :let [edges (get graph step)]
            err (cond
                  (nil? edges) [(str "`outcomes " step "`: the graph has no step `" step "`")]
                  (nested? step) [(str "`outcomes " step "`: `" step "` is a spec, and its outcomes are its :out")]
                  (join-step? step) [(str "`outcomes " step "`: `" step "` is a join, whose outcomes are its steps' combined")]
                  :else (concat
                          (for [o (sort-by str (keys preds)) :when (not (contains? edges o))]
                            (str "`outcomes " step "` gives " o ", which is not an outcome of the step in the graph"))
                          (for [o (sort-by str (keys edges))
                                :when (and (keyword? o) (not (contains? preds o))
                                           (not (contains? (get (state-outcomes e) step) o)))]
                            (str "`outcomes " step "` leaves out " o ", an outcome of the step in the graph"))))]
        err)
      (state-step-errors e))))

(defn state-errors
  "A state outcome that names no refinement, and a keyword outcome beside
  states with no predicate."
  [e refs]
  (let [given (outcomes-given e)]
    (for [[step edges] (:behaviour-graph e)
          :when (some symbol? (keys edges))
          o (sort-by str (keys edges))
          :let [err (cond
                      (and (symbol? o) (not (contains? refs o)))
                      (str "step `" step "` names outcome `" o "`, which is no refinement or data constructor of the spec")
                      (and (keyword? o) (not (contains? given step)))
                      (str "step `" step "` names states as outcomes, so " o " needs a predicate too: (outcomes "
                           step " {" o " pred})"))]
          :when err]
      err)))

(defn tagged-as
  "The outcome among outcomes tag reads as: itself, or its constructor's."
  [outcomes tag]
  (some #(when (or (= tag %) (and (keyword? %) (= tag (ctor-of %)))) %) outcomes))
