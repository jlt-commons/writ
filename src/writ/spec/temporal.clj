(ns writ.spec.temporal
  "Temporal patterns over the runs of a behaviour graph: never, always,
  once, before, after and leads-to, each with an optional scope.

  A run is a sequence of positions: entering a step with a value, a
  step's outcome with the value it passes on, and the outcome of the
  spec the run ends in.  An event names positions:

    fetch-profile          entering the step
    :fetch-profile/found   the step's outcome :found
    :done                  the run ending in :done, an outcome in :out
    (or e ...)             any of them
    (e pred)               e, where pred holds of its value
    (fn [v] ...)           any position whose value pred holds of

  A pattern is a monitor, a finite automaton over the positions, so its
  verdict on a run that finished is holds or violated, and on one cut
  off before it finished, holds, violated or inconclusive (LTL3): the
  verdict every continuation of the run would agree on, if any.

  This namespace parses the forms, steps the monitor, and decides a
  pattern over the graph alone where it can (analyze); writ.spec.behaviour
  makes the laws for the rest."
  (:require [clojure.string :as str]
            [writ.spec.calls :refer [find-cycle]]))

;; --- the forms ----------------------------------------------------------------------

(def kinds
  "The patterns, and the events each takes."
  {:never [:p] :always [:p] :once [:p] :before [:a :b] :after [:a :b] :leads-to [:a :b]})

(def ^:private scope-heads '#{globally before after between})

(defn scope-form?
  "Is x a scope: (globally), (before r), (after q), (between q r) or
  (after q :until r)?"
  [x]
  (and (seq? x) (contains? scope-heads (first x))))

(defn- bad-form! [form why]
  (throw (ex-info (str "`" (pr-str form) "`: " why) {:writ/temporal form})))

(defn- fn-form? [x]
  (and (seq? x) (contains? '#{fn fn*} (first x))))

(defn- parse-event
  "Event form x as data: {:step s}, {:out o}, {:step s :outcome o},
  {:or [..]}, or {:pred p :of e} (e nil for a bare predicate)."
  [form x]
  (cond
    (simple-symbol? x) {:step x}
    (and (keyword? x) (nil? (namespace x))) {:out x}
    (keyword? x) {:step (symbol (namespace x)) :outcome (keyword (name x))}
    (fn-form? x) {:pred x}
    (and (seq? x) (= 'or (first x)) (next x)) {:or (mapv #(parse-event form %) (rest x))}
    (and (seq? x) (= 2 (count x)) (or (fn-form? (second x)) (symbol? (second x))))
    {:pred (second x) :of (parse-event form (first x))}
    :else (bad-form! form (str (pr-str x) " is not an event: a step, :step/outcome, an outcome in :out, "
                               "(or e ...), (e pred) or (fn [v] ...)"))))

(defn- parse-scope [form x]
  (let [[h & args] x
        ev #(parse-event form %)]
    (cond
      (and (= 'globally h) (empty? args)) {:kind :globally}
      (and (= 'before h) (= 1 (count args))) {:kind :before :r (ev (first args))}
      (and (= 'after h) (= 1 (count args))) {:kind :after :q (ev (first args))}
      (and (= 'after h) (= 3 (count args)) (= :until (second args)))
      {:kind :until :q (ev (first args)) :r (ev (nth args 2))}
      (and (= 'between h) (= 2 (count args))) {:kind :between :q (ev (first args)) :r (ev (second args))}
      :else (bad-form! form (str (pr-str x) " is not a scope: (globally), (before r), (after q), "
                                 "(between q r) or (after q :until r)")))))

(defn- number-preds
  "Pattern p with each predicate event given an :id, and :preds, the
  predicates by id."
  [p]
  (let [n (atom -1)
        preds (atom [])
        number (fn number [ev]
                 (cond-> ev
                   (:or ev) (update :or #(mapv number %))
                   (:of ev) (update :of number)
                   (:pred ev) (assoc :id (do (swap! preds conj (:pred ev)) (swap! n inc)))))
        p (-> p
              (update :roles #(into {} (for [[k ev] %] [k (number ev)])))
              (update :scope #(cond-> % (:q %) (update :q number) (:r %) (update :r number))))]
    (assoc p :preds @preds)))

(defn parse
  "Pattern form (kind arg ...) as data: {:kind :roles {role event} :scope
  :form :preds}.  (never a b), b never after a, is (never b (after a))."
  [form]
  (let [kind (keyword (name (first form)))
        args (vec (rest form))
        [args scope] (if (and (seq args) (scope-form? (peek args))) [(pop args) (peek args)] [args nil])
        roles (get kinds kind)
        two-never? (and (= :never kind) (= 2 (count args)))]
    (when-not roles (bad-form! form "is not a pattern: never, always, once, before, after or leads-to"))
    (when (and two-never? scope)
      (bad-form! form "(never a b) is (never b (after a)), which has its scope; give one or the other"))
    (when-not (or two-never? (= (count roles) (count args)))
      (bad-form! form (str "takes " (str/join " and " (map name roles)) ", events, and then a scope if any")))
    (number-preds
      {:kind kind :form form
       :roles (if two-never?
                {:p (parse-event form (second args))}
                (zipmap roles (map #(parse-event form %) args)))
       :scope (cond two-never? {:kind :after :q (parse-event form (first args))}
                    scope (parse-scope form scope)
                    :else {:kind :globally})})))

;; --- events against the graph ----------------------------------------------------------

(defn- base-events [ev]
  (cond (:or ev) (mapcat base-events (:or ev))
        (:of ev) (base-events (:of ev))
        (:pred ev) []
        :else [ev]))

(defn events
  "Every event pattern p names."
  [p]
  (concat (vals (:roles p)) (keep (:scope p) [:q :r])))

(defn- event-error
  "What is wrong with base event ev against graph {step {outcome
  target}} and the spec's outcomes outs, or nil."
  [graph outs ev]
  (let [edges (get graph (:step ev))]
    (cond
      (:out ev) (when-not (contains? outs (:out ev))
                  (str (:out ev) " is not an outcome in :out"))
      (nil? edges) (str "the graph has no step `" (:step ev) "`")
      (and (:outcome ev) (not-any? #(= (name (:outcome ev)) (name %)) (keys edges)))
      (str "`" (:step ev) "` has no outcome " (:outcome ev) " in the graph"))))

(defn errors
  "What is wrong with pattern p, as named, against graph {step {outcome
  target}} and outs, the outcomes in :out."
  [p nm graph outs]
  (for [ev (events p)
        b (base-events ev)
        :let [err (event-error graph outs b)]
        :when err]
    (str "pattern `" nm "`, " (pr-str (:form p)) ": " err)))

;; --- positions and the monitor -----------------------------------------------------------

(defn base-match?
  "Does ev name position pos, taking every predicate in it to hold?"
  [ev pos]
  (cond
    (:or ev) (boolean (some #(base-match? % pos) (:or ev)))
    (:pred ev) (if (:of ev) (base-match? (:of ev) pos) true)
    (:outcome ev) (and (= :outcome (:kind pos)) (= (:step ev) (:step pos))
                       (= (name (:outcome ev)) (name (:outcome pos))))
    (:step ev) (and (= :step (:kind pos)) (= (:step ev) (:step pos)))
    :else (and (= :end (:kind pos)) (= (:out ev) (:out pos)))))

(defn- holds?
  "Does ev hold at pos, its predicates' values given by vals, id -> bool?"
  [ev pos vals]
  (cond
    (:or ev) (boolean (some #(holds? % pos vals) (:or ev)))
    (:pred ev) (and (if (:of ev) (holds? (:of ev) pos vals) true) (boolean (get vals (:id ev))))
    :else (base-match? ev pos)))

(defn- pred-events [ev]
  (cond (:or ev) (mapcat pred-events (:or ev))
        (:pred ev) (cons ev (when (:of ev) (pred-events (:of ev))))
        :else []))

(defn pred-ids-at
  "The ids of p's predicate events that apply at pos: those whose event
  names it, taking predicates to hold."
  [p pos]
  (vec (sort (distinct (for [ev (events p), pe (pred-events ev) :when (base-match? pe pos)] (:id pe))))))

(defn truths
  "Which of p's roles hold at pos, vals the predicates' values."
  [p pos vals]
  (into {:step? (= :step (:kind pos))}
        (for [[k ev] (concat (:roles p) (select-keys (:scope p) [:q :r]))]
          [k (holds? ev pos vals)])))

;; the window: the part of a run the scope opens, and the pattern's state in it

(defn- w-init [kind]
  (case kind :before :none false))

(defn- w-step
  "The pattern's state in its window after a position where m holds."
  [kind w m]
  (case kind
    (:never :once) (or w (:p m))
    :always (or w (and (:step? m) (not (:p m))))
    :before (cond (not= :none w) w (:a m) :sat (:b m) :bad :else :none)
    (:after :leads-to) (and (or w (:a m)) (not (:b m)))))

(defn- w-bad?
  "Is a window that ends in pattern state w violated?"
  [kind w]
  (case kind
    (:never :always) (boolean w)
    :once (not w)
    :before (= :bad w)
    (:after :leads-to) (boolean w)))

(defn init
  "The monitor of pattern p before a run: {:sc :in|:out|:spent :w :bad}."
  [p]
  {:sc (if (contains? #{:globally :before} (:kind (:scope p))) :in :out)
   :w (w-init (:kind p)) :bad false})

(defn- close
  "st with its window closed: counted, and left by sc."
  [p st sc]
  (assoc st :sc sc :bad (or (:bad st) (w-bad? (:kind p) (:w st))) :w (w-init (:kind p))))

(defn- open [p st m]
  (assoc st :sc :in :w (w-step (:kind p) (w-init (:kind p)) m)))

(defn- scoped
  "The monitor of pattern p after a position where m holds, by its scope."
  [p st m]
  (let [in? (= :in (:sc st))
        inside (assoc st :w (w-step (:kind p) (:w st) m))]
    (case (:kind (:scope p))
      :globally inside
      :before (cond (not in?) st (:r m) (close p st :spent) :else inside)
      :after (cond in? inside (:q m) (open p st m) :else st)
      (:between :until) (cond (and in? (:r m)) (close p st :out)
                              in? inside
                              (and (:q m) (not (:r m))) (open p st m)
                              :else st))))

(defn- settled-bad?
  "Is the open window of st violated whatever follows: a pattern whose
  violation nothing undoes, in a scope that counts a window left open?"
  [p st]
  (and (= :in (:sc st))
       (contains? #{:never :always :before} (:kind p))
       (contains? #{:globally :after :until} (:kind (:scope p)))
       (w-bad? (:kind p) (:w st))))

(defn step
  "The monitor of pattern p after a position where m holds (truths).  A
  violation is marked :bad as soon as nothing that follows can undo it."
  [p st m]
  (let [st' (scoped p st m)]
    (cond-> st' (settled-bad? p st') (assoc :bad true))))

(defn end-bad?
  "Is a run that ends with monitor st violated?  A window still open at
  the end counts for the scopes that do not wait for it to close."
  [p st]
  (or (:bad st)
      (and (= :in (:sc st))
           (contains? #{:globally :after :until} (:kind (:scope p)))
           (w-bad? (:kind p) (:w st)))))

(defn- letters
  "Every combination of p's roles holding at a position."
  [p]
  (let [ks (vec (concat [:step?] (keys (:roles p)) (keys (select-keys (:scope p) [:q :r]))))]
    (for [i (range (bit-shift-left 1 (count ks)))]
      (into {} (map-indexed (fn [j k] [k (bit-test i j)]) ks)))))

(defn verdict
  "The verdict on a run cut off with monitor st, the one every
  continuation agrees on: :holds, :violated or :inconclusive (LTL3)."
  [p st]
  (let [ls (letters p)
        seen (loop [todo [st] seen #{st}]
               (if-let [s (first todo)]
                 (let [ns (remove seen (distinct (map #(step p s %) ls)))]
                   (recur (concat (rest todo) ns) (into seen ns)))
                 seen))
        bads (map #(end-bad? p %) seen)]
    (cond (every? true? bads) :violated
          (not-any? true? bads) :holds
          :else :inconclusive)))

(defn run-verdict
  "The verdict of pattern p on a run, its positions ps (each with :v),
  pred a fn of a predicate and a value; finished? when the run ended in
  an outcome of the spec, else it was cut off."
  [p ps pred finished?]
  (let [st (reduce (fn [st pos]
                     (let [vals (into {} (for [id (pred-ids-at p pos)]
                                           [id (boolean (pred (nth (:preds p) id) (:v pos)))]))]
                       (step p st (truths p pos vals))))
                   (init p) ps)]
    (if finished?
      (if (end-bad? p st) :violated :holds)
      (verdict p st))))

;; --- over the graph ------------------------------------------------------------------------

(defn- valuations
  "Every assignment of truth values to ids."
  [ids]
  (reduce (fn [vs id] (for [v vs, b [true false]] (assoc v id b))) [{}] ids))

(defn- after-pos
  "The monitors p may be in after pos from st, any predicate either way."
  [p st pos]
  (distinct (for [v (valuations (pred-ids-at p pos))] (step p st (truths p pos v)))))

(defn- edge-outcomes
  "From node [s st], along s's edge o to t: the monitors after the
  outcome and the position it leads to, each [st' broken?]."
  [p st s o t]
  (for [st1 (after-pos p st {:kind :outcome :step s :outcome o})
        st2 (after-pos p st1 (if (keyword? t) {:kind :end :out t} {:kind :step :step t}))]
    [st2 (if (keyword? t) (end-bad? p st2) (:bad st2))]))

(defn- explore
  "The product of graph and p's monitor from the first step: {:nodes
  {[s st] parent} :edges [[node o node']] :broken {[s o] [[node broken?]
  ...]} :start-broken [broken? ...]}, parent [node o] or nil."
  [p graph entry]
  (let [starts (after-pos p (init p) {:kind :step :step entry})
        start-nodes (for [st starts :when (not (:bad st))] [entry st])]
    (loop [todo (vec start-nodes)
           acc {:nodes (zipmap start-nodes (repeat nil)) :edges [] :broken {}
                :start-broken (map :bad starts)}]
      (if-let [[s st :as node] (first todo)]
        (let [outs (for [[o t] (sort-by (comp str key) (get graph s))
                         [st2 broken?] (edge-outcomes p st s o t)]
                     {:o o :t t :st2 st2 :broken? broken?})
              fresh (distinct (for [{:keys [t st2 broken?]} outs
                                    :when (and (symbol? t) (not broken?) (not (contains? (:nodes acc) [t st2])))]
                                [t st2]))
              parent (into {} (for [{:keys [o t st2]} outs] [[t st2] [node o]]))]
          (recur (into (subvec todo 1) fresh)
                 (-> acc
                     (update :nodes into (for [n fresh] [n (get parent n)]))
                     (update :edges into (for [{:keys [o t st2 broken?]} outs :when (and (symbol? t) (not broken?))]
                                           [node o [t st2]]))
                     (update :broken (fn [b] (reduce (fn [b {:keys [o broken?]}] (update b [s o] (fnil conj []) [node broken?]))
                                                     b outs))))))
        acc))))

(defn- path-to
  "The run to node, as [[step outcome] ...], from the parents."
  [nodes node]
  (loop [n node acc ()]
    (if-let [[prev o] (get nodes n)]
      (recur prev (cons [(first prev) o] acc))
      (vec acc))))

(defn show-run
  "A run as it reads: each step and its outcome, then where the last
  outcome leads, `parse-request :ok -> validate-session :authorized ->
  :done`; a step that gives one outcome several times running is shown
  once, with the count."
  [hops end]
  (str/join " -> " (concat (for [run (partition-by identity hops)
                                 :let [[s o] (first run)]]
                             (str s " " o (when (next run) (str " (" (count run) " times)"))))
                           (when end [(str end)]))))

(defn- pending-cycle
  "A loop of the product whose window waits on every node: a run that
  goes round it forever never meets leads-to's second event."
  [p {:keys [nodes edges]}]
  (let [pending? (fn [[_ st]] (and (not (:bad st)) (end-bad? p st)))
        es (for [[a o b] edges :when (and (pending? a) (pending? b))] [a o b])]
    (first (keep #(find-cycle es %) (filter pending? (keys nodes))))))

(defn analyze
  "Pattern p over graph {step {outcome target}} from step entry, the
  values that flow taken to make any predicate either true or false:

    {:verdict :holds}                no path of the graph breaks it
    {:verdict :broken :run s}        one does whatever the values: s the run
    {:verdict :law :steps #{s} ...}  some do, depending on the values;
                                      :steps, where a run may break it, by
                                      the outcome a step gives
                                      (:start true when the first step's
                                      input may), :loop when leads-to may
                                      wait forever round a loop

  :broken is only claimed of an edge whose step gives that outcome for
  some input that reaches it, which its edge law checks: every way to
  the step breaks the pattern there.  plain? says which steps those
  laws hold of (fn steps, not nested specs)."
  [p graph entry plain?]
  (let [{:keys [nodes broken start-broken] :as x} (explore p graph entry)
        forced (first (for [[[s o] rs] (sort-by (comp str key) broken)
                            :when (and (plain? s) (every? second rs))]
                        [s o (ffirst rs)]))
        some-broken (for [[[s o] rs] broken :when (some second rs)] [s o])
        loop* (when (= :leads-to (:kind p)) (pending-cycle p x))]
    (cond
      (and (seq start-broken) (every? true? start-broken))
      {:verdict :broken :run (show-run [] entry)}
      forced (let [[s o node] forced]
               {:verdict :broken
                :run (show-run (conj (path-to nodes node) [s o]) (get-in graph [s o]))})
      (or (seq some-broken) (some true? start-broken) loop*)
      (cond-> {:verdict :law :steps (set (map first some-broken)) :start (boolean (some true? start-broken))}
        loop* (assoc :loop (mapv first loop*)))
      :else {:verdict :holds})))
