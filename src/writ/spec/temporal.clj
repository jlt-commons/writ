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
            [writ.spec.calls :refer [find-cycle reachable]]))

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

(defn names
  "[name pattern] for each pattern form of forms, in order, prefix the
  graph's name: `g#kind`, or `g#kind.k` where there is more than one of
  the kind."
  [prefix forms]
  (let [ps (mapv parse forms)
        counts (frequencies (map :kind ps))
        seen (atom {})]
    (vec (for [p ps
               :let [k (:kind p)
                     i (get (swap! seen update k (fnil inc 0)) k)]]
           [(str prefix "#" (name k) (when (> (get counts k) 1) (str "." i))) p]))))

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

(defn- join? [t] (and (symbol? t) (str/includes? (name t) "&")))

(defn- arrive
  "[positions node] after step s gives o along its edge to t: the
  outcome, then entering t (a step) or ending there (an outcome of the
  spec, node t itself); a fork's node is its steps not yet entered."
  [s o t]
  (let [out {:kind :outcome :step s :outcome o}]
    (cond (keyword? t) [[out {:kind :end :out t}] t]
          (and (seq? t) (= 'all (first t))) [[out] {:all t :bs (mapv (fn [b] [:enter b]) (rest t))}]
          (and (seq? t) (= 'any (first t))) [[out] {:any t :entered #{}}]
          :else [[out {:kind :step :step t}] t])))

(defn- step-moves
  "The moves from step s of graph: each outcome along its edge."
  [graph s]
  (for [[o t] (sort-by (comp str key) (get graph s))
        :let [[ps to] (arrive s o t)]]
    {:ps ps :to to :label [s o] :key [s o]}))

(defn- join-move
  "The move once every branch of all-node node is at its join: the join
  gives its steps' combined outcome (combine) along its edge."
  [graph joins combine bs]
  (let [[_ m o] (first bs)
        j (get-in graph [m o])
        by (into {} (map (fn [[_ m o]] [m o]) bs))
        jo (combine j (mapv by (:members (get joins j))))
        t (get-in graph [j jo])]
    (when (and jo t)
      (let [[ps to] (arrive j jo t)]
        [{:ps ps :to to :label [j jo] :key [j jo]}]))))

(defn- branch-moves
  "The moves of one branch, in state [k x]: enter its next step x, or
  its running step x gives an outcome; each with :st, its next state."
  [graph [k x]]
  (case k
    :enter [{:ps [{:kind :step :step x}] :st [:run x] :key [:enter x]}]
    :run (for [[o t] (sort-by (comp str key) (get graph x))]
           {:ps [{:kind :outcome :step x :outcome o}] :st (if (join? t) [:done x o] [:enter t])
            :label [x o] :key [x o]})
    :done []))

(defn- moves
  "The moves a run can make from node of graph: a step, or, where steps
  run at once, the state of each branch ({:all t :bs [[:enter s] | [:run
  s] | [:done s o]]}, {:any t :entered #{s}}).  Each {:ps positions :to
  node :label [step outcome] or nil :key}.  A branch enters its next step,
  or its step gives an outcome, in any order with the others'; once
  every branch is at its join, the join gives its outcome, its steps'
  combined (combine).  Of `any`'s steps, each is entered, and the first
  to give an outcome goes on by its edges."
  [graph joins combine node]
  (cond
    (symbol? node) (step-moves graph node)
    (and (:all node) (every? #(= :done (first %)) (:bs node))) (join-move graph joins combine (:bs node))
    (:all node) (for [[i b] (map-indexed vector (:bs node))
                      mv (branch-moves graph b)]
                  (-> mv (dissoc :st) (assoc :to (assoc-in node [:bs i] (:st mv)))))
    (:any node) (concat (for [b (rest (:any node)) :when (not (contains? (:entered node) b))]
                          {:ps [{:kind :step :step b}] :to (update node :entered conj b) :key [:enter b]})
                        (mapcat #(step-moves graph %) (sort (:entered node))))))

(defn- move-outcomes
  "The monitors p may be in after the positions ps of a move from st,
  each [st' broken?]; end? when the move ends the run."
  [p st ps end?]
  (for [st2 (reduce (fn [sts pos] (distinct (mapcat #(after-pos p % pos) sts))) [st] ps)]
    [st2 (if end? (end-bad? p st2) (:bad st2))]))

(defn- explore
  "The product of graph and p's monitor from the first step: {:nodes
  {[n st] parent} :edges [[node label node']] :broken {key [[node
  broken?] ...]} :start-broken [broken? ...]}, parent [node label] or
  nil, n a step or the state of steps run at once (moves)."
  ([p graph entry] (explore p graph entry {}))
  ([p graph entry {:keys [joins combine]}]
   (let [starts (after-pos p (init p) {:kind :step :step entry})
         start-nodes (for [st starts :when (not (:bad st))] [entry st])]
     (loop [todo (vec start-nodes)
            acc {:nodes (zipmap start-nodes (repeat nil)) :edges [] :broken {}
                 :start-broken (map :bad starts)}]
       (if-let [[n st :as node] (first todo)]
         (let [outs (for [{:keys [ps to label key]} (moves graph joins combine n)
                          [st2 broken?] (move-outcomes p st ps (keyword? to))]
                      {:label label :key key :t to :st2 st2 :broken? broken?})
               fresh (distinct (for [{:keys [t st2 broken?]} outs
                                     :when (and (not (keyword? t)) (not broken?) (not (contains? (:nodes acc) [t st2])))]
                                 [t st2]))
               parent (into {} (for [{:keys [label t st2]} outs] [[t st2] [node label]]))]
           (recur (into (subvec todo 1) fresh)
                  (-> acc
                      (update :nodes into (for [n fresh] [n (get parent n)]))
                      (update :edges into (for [{:keys [label t st2 broken?]} outs :when (and (not (keyword? t)) (not broken?))]
                                            [node label [t st2]]))
                      (update :broken (fn [b] (reduce (fn [b {:keys [key broken?]}] (update b key (fnil conj []) [node broken?]))
                                                      b outs))))))
         acc)))))

(defn- path-to
  "The run to node, as [[step outcome] ...], from the parents."
  [nodes node]
  (loop [n node acc ()]
    (if-let [[prev label] (get nodes n)]
      (recur prev (if label (cons label acc) acc))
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
  ([p graph entry plain?] (analyze p graph entry plain? {}))
  ([p graph entry plain? conc]
  (let [{:keys [nodes broken start-broken] :as x} (explore p graph entry conc)
        forced (first (for [[[s o] rs] (sort-by (comp str key) broken)
                            :when (and (symbol? s) (plain? s) (every? second rs))]
                        [s o (ffirst rs)]))
        some-broken (for [[[s o] rs] broken :when (some second rs)] (if (= :enter s) [o nil] [s o]))
        loop* (when (= :leads-to (:kind p)) (pending-cycle p x))]
    (cond
      (and (seq start-broken) (every? true? start-broken))
      {:verdict :broken :run (show-run [] entry)}
      forced (let [[s o node] forced
                   t (get-in graph [s o])]
               {:verdict :broken
                :run (show-run (conj (path-to nodes node) [s o]) (when-not (join? t) t))})
      (or (seq some-broken) (some true? start-broken) loop*)
      (cond-> {:verdict :law :steps (set (map first some-broken)) :start (boolean (some true? start-broken))}
        loop* (assoc :loop (mapv first loop*)))
      :else {:verdict :holds}))))

(defn static-errors
  "What is wrong with the patterns named, [[name p] ...], against graph
  and outs, the outcomes in :out: an event naming what the graph lacks,
  else the graph breaking it whatever the values (analysis-of, a fn of
  a pattern to analyze's verdict), named with the run that breaks it."
  [named graph outs analysis-of]
  (for [[nm p] named
        err (let [errs (errors p nm graph outs)]
              (if (seq errs)
                errs
                (let [a (analysis-of p)]
                  (when (= :broken (:verdict a))
                    [(str "pattern `" nm "`, " (pr-str (:form p)) ", is broken by the graph whatever the values: "
                          (:run a))]))))]
    err))

;; --- runs and what is said of them ---------------------------------------------------------

(defn run-positions
  "The positions of a walk of a behaviour graph, {:visits [[step outcome]
  ...] :seen [[step input result] ...] :passed [value ...] :end [outcome
  value]}: each step entered, the outcome it gave and the value passed
  on, and the outcome of the spec the run ended in."
  [w]
  (concat
    (mapcat (fn [[s o] [_ x] v]
              (cons {:kind :step :step s :v x}
                    (when o [{:kind :outcome :step s :outcome o :v v}])))
            (:visits w) (:seen w) (concat (:passed w) (repeat nil)))
    (when-let [[o v] (:end w)] [{:kind :end :out o :v v}])))

(defn note
  "What a report says of a pattern reading {:name :p :how :why} that is
  not a composed law, or nil."
  [{:keys [name p how why]}]
  (let [f (pr-str (:form p))]
    (case how
      :holds (str "pattern `" name "`, " f ", holds over the graph"
                  (if why (str ": " why) ": no path of it breaks it"))
      :walked (str "pattern `" name "`, " f ": " why ", so its law walks runs from :in and is only tested")
      :none (str "pattern `" name "`, " f ", is not checked: " why)
      :broken (str "pattern `" name "`, " f ", is broken by the graph")
      nil)))

(defn obligation-text
  "What pattern p obliges, with analysis a of it over the graph."
  [p a]
  (str (pr-str (:form p)) ", "
       (case (:verdict a)
         :holds "which holds over the graph"
         :broken (str "which the graph breaks: " (:run a))
         "a law over the runs")))

;; --- the law over the paths ------------------------------------------------------------------
;;
;; The law a pattern the values decide is, where every step a run may
;; break it at composes from the first step: the paths of the graph that
;; come to no step twice, as one tree, each step called once, the monitor
;; stepped as the law is made, a predicate a test of the value it is
;; asked of, and false where the run breaks the pattern.  It names the
;; target's steps and the spec's predicates only.

(defn- proc
  "Form for position pos, of value form vform, met with monitor st of
  pattern p: false where it breaks p, else (k st'), st' the monitor
  after it.  A predicate the position turns on is a test, pred-form a
  fn of the predicate and the value form to it."
  [p pred-form st pos vform k]
  (letfn [(go [ids vals]
            (if-let [id (first ids)]
              (let [a (go (rest ids) (assoc vals id true))
                    b (go (rest ids) (assoc vals id false))]
                (if (= a b) a (list 'if (pred-form (nth (:preds p) id) vform) a b)))
              (let [st' (step p st (truths p pos vals))]
                (if (if (= :end (:kind pos)) (end-bad? p st') (:bad st'))
                  false
                  (k st')))))]
    (go (pred-ids-at p pos) {})))

(defn- edge-form
  "Form for step s's edge o to t, hop h its test of the step's result,
  bound to r, and the value it passes on, bound to v: the outcome and
  where it leads; then (k st) at t, a step.  true where nothing on it
  can break p."
  [p pred-form st [s o t] h [r v] k]
  (let [end? (keyword? t)
        inner (proc p pred-form st {:kind :outcome :step s :outcome o} v
                    (fn [st1] (proc p pred-form st1 (if end? {:kind :end :out t} {:kind :step :step t}) v
                                    (fn [st2] (if end? true (k st2))))))]
    (if (true? inner)
      true
      (list 'if ((:run h) r)
            (if (some #{v} (tree-seq coll? seq inner)) (list 'let [v ((:value h) r)] inner) inner)
            true))))

(defn law-form
  "The body of pattern p's law over in: every path from step entry of
  graph that comes to no step twice and leads to one of steps, as one
  tree, each step called once, false where the run breaks p; true when
  none can.  hop-of gives the test and value of a step's outcome
  ({:run f :value f}, fns of the result's form), nested? the steps not
  to call, and pred-form a predicate's test of a value form."
  [p {:keys [graph entry steps hop-of nested? pred-form]}]
  (let [es (for [[s edges] graph, [o t] edges :when (symbol? t)] [s o t])
        toward (set (filter #(some (reachable es %) steps) (keys graph)))
        sym #(symbol (str %1 "__" %2))
        and* #(if (next %) (cons 'and %) (first %))]
    (letfn [(at [st s x n seen]
              (let [fs (remove true? (for [[o t] (sort-by (comp str key) (get graph s))]
                                       (edge-form p pred-form st [s o t] (hop-of s o) [(sym "r" n) (sym "in" n)]
                                                  (fn [st2] (if (or (contains? seen t) (not (toward t)) (nested? t))
                                                              true
                                                              (at st2 t (sym "in" n) (inc n) (conj seen t)))))))]
                (if (empty? fs) true (list 'let [(sym "r" n) (list s x)] (and* fs)))))]
      (proc p pred-form (init p) {:kind :step :step entry} 'in
            #(if (toward entry) (at % entry 'in 1 #{entry}) true)))))

;; --- how each pattern is checked ---------------------------------------------------------------

(defn oid
  "The obligation id of pattern nm of graph gname."
  [gname nm]
  (str "behaviour." gname ".pattern." (subs nm (inc (count (str gname))))))

(defn- law-of
  "How pattern p, which the graph leaves to the values (analysis a), is
  checked, in env (readings): {:prop form} composed from :in, {:walk
  why}, {:holds why} when no path that finishes reaches where it could
  break, or {:none why}."
  [{:keys [entry paths-to chained? in-type] :as env} p a]
  (let [steps (sort-by str (cond-> (:steps a) (:start a) (conj entry)))
        reached (map paths-to steps)]
    (cond
      chained? {:none "the steps call each other, so a run is not a walk of the graph"}
      (:concurrent? env) {:walk "steps run at once on its runs, so it is read on every order they may run in"}
      (:loop a) {:walk (str "leads-to may wait round the loop " (str/join " -> " (:loop a)))}
      (some :walk reached) {:walk (some :walk reached)}
      :else (let [f (law-form p (assoc env :steps steps))]
              (if (true? f)
                {:holds "no run that finishes reaches where it could break it"}
                {:prop (list 'forall ['in in-type] f)})))))

(defn readings
  "How each pattern of env is checked: [{:name :p :analysis :how :prop
  :why}], :how :holds (the graph keeps it), :broken (the graph breaks
  it: a static error), :composed, :walked or :none.  env: :named
  [[name p] ...], :analysis-of (a pattern's analyze), :graph, :entry,
  :paths-to (a step's {:paths ..} or {:walk why}), :chained? (do the
  steps call each other), :in-type, and law-form's :hop-of, :nested?
  and :pred-form; with no :paths-to, by the graph alone."
  [{:keys [named analysis-of] :as env}]
  (vec (for [[nm p] named
             :let [a (analysis-of p)
                   r (when (and (= :law (:verdict a)) (:paths-to env)) (law-of env p a))]]
         {:name nm :p p :analysis a
          :how (cond (or (not= :law (:verdict a)) (nil? r)) (:verdict a)
                     (:holds r) :holds (:prop r) :composed (:walk r) :walked :else :none)
          :prop (:prop r)
          :why (or (:holds r) (:walk r) (:none r))})))

(defn laws
  "The laws of the readings that are laws, of graph gname over in-type:
  composed ones as read, walked ones over (walked-prop name); run-of,
  the spec and depth a failure's run is shown by."
  [readings gname in-type run-of walked-prop]
  (for [{:keys [name p how prop why]} readings
        :when (contains? #{:composed :walked} how)]
    (cond-> {:name (symbol name) :oid (oid gname name) :run-of (assoc run-of :pattern name)
             :explain (str "every run must meet " (pr-str (:form p)) ", and one does not")
             :prop (or prop (list 'forall ['in in-type] (walked-prop name)))}
      (= :walked how) (assoc :walked why))))

(defn plan-items
  "Each reading as a plan shows it: {:name :form :how :why :run}."
  [readings]
  (for [{:keys [name p how why analysis]} readings]
    {:name name :form (:form p) :how how :why why :run (:run analysis)}))

(defn show-walk
  "A walk of a behaviour graph, cut off at depth, as show-run reads it,
  and where it stopped if not at an outcome of the spec."
  [w depth]
  (str (show-run (:visits w) (first (:end w)))
       (cond (:cut-off w) (str " -> " (:cut-off w) " ... (cut off at " depth " steps)")
             (not (:end w)) " (a result in none of the step's outcomes)")))

(def ^:private max-orders
  "The most orders of a run's positions a walked pattern is read on,
  where steps run at once."
  512)

(defn- merges
  "Every merge of position sequences xs and ys that keeps the order of
  each."
  [xs ys]
  (cond (empty? xs) [ys]
        (empty? ys) [xs]
        :else (concat (map #(cons (first xs) %) (merges (rest xs) ys))
                      (map #(cons (first ys) %) (merges xs (rest ys))))))

(defn interleavings
  "The position sequences trace (a walk's :trace) stands for: each
  {:par [trace ...]} of steps run at once read in every order its
  branches may run in, each branch's own order kept; at most max-orders."
  [trace]
  (letfn [(orders [items]
            (if-let [x (first items)]
              (let [here (if (:par x)
                           (reduce (fn [acc t] (for [a acc, b (orders t), m (merges a b)] m))
                                   [()] (:par x))
                           [[x]])]
                (for [h (take max-orders here), r (take max-orders (orders (rest items)))]
                  (concat h r)))
              [()]))]
    (take max-orders (orders trace))))

(defn show-order
  "Positions ps of a run as they read, where steps run at once: a step
  entered and its outcome next to it as `s o`, one entered with another's
  between as `s starts`, then the outcome it ends in."
  [ps]
  (loop [ps (seq ps) acc []]
    (if-let [[x & more] ps]
      (case (:kind x)
        :step (if (and (= :outcome (:kind (first more))) (= (:step x) (:step (first more))))
                (recur (rest more) (conj acc (str (:step x) " " (:outcome (first more)))))
                (recur more (conj acc (str (:step x) " starts"))))
        :outcome (recur more (conj acc (str (:step x) " " (:outcome x))))
        :end (recur more (conj acc (str (:out x)))))
      (str/join " -> " acc))))

(defn breaking-order
  "The first order of walk w's positions (interleavings) that breaks
  pattern p, pred a fn of a predicate and a value, or nil."
  [p w pred]
  (when (:trace w)
    (first (filter #(= :violated (run-verdict p % pred (some? (:end w)))) (interleavings (:trace w))))))

(defn walk-verdict
  "The verdict of pattern p on walk w of a behaviour graph, pred a fn of
  a predicate and a value: decided if the run finished, else only where
  every continuation agrees.  Where steps ran at once, on every order
  they may run in (interleavings): :violated if one breaks it, else
  :inconclusive if one is, else :holds."
  [p w pred]
  (let [orders (if (:trace w) (interleavings (:trace w)) [(run-positions w)])
        vs (set (map #(run-verdict p % pred (some? (:end w))) orders))]
    (cond (contains? vs :violated) :violated
          (contains? vs :inconclusive) :inconclusive
          :else :holds)))
