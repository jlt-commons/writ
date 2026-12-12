(ns writ.spec.behaviour-reading
  "What a check reads of a behaviour spec's code before any law runs,
  for check and for the plan: the static errors (the graph's own, the
  steps' outcomes, the routing, then the data chain), each stage
  stopping the next; the frames of the steps and the keys they read
  (writ.spec.behaviour-chain); and, gathered for writ.spec.behaviour-plan,
  each step with its reading and its laws (describe).  The laws
  themselves are writ.spec.behaviour's."
  (:require [clojure.string :as str]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-chain :as chain]
            [writ.spec.behaviour-route :as broute]
            [writ.spec.behaviour-induction :as induction]
            [writ.spec.liveness :as liveness]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.behaviour-graph :refer [graph-errors graph-name nested? pattern-analysis pattern-names
                                                spec-of step-fns tagged-as]
             :as bgraph]
            [writ.spec.calls :refer [find-cycle]]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.env-graph :as env]
            [writ.spec.interface :as iface]
            [writ.spec.prop :as prop]
            [writ.spec.returns :as returns]
            [writ.spec.static :refer [refines-of]]
            [writ.spec.temporal :as temporal]))

;; --- frames and the data chain (writ.spec.behaviour-chain) -----------------------------
;;
;; A step's frame, per outcome, is read off what each of its return paths
;; tagged with it passes on, against the shape writ infers for what
;; reaches the step (bh/edge-shapes).  The data chain is what reaches each
;; step against what it reads: the keys a step reads, and a nested
;; spec's :in, must come with something that reaches it.  Both are
;; static: a `changes` cap the code's frame breaks, or a key no path into
;; a step brings, is an error naming the code path; what writ cannot read
;; is left to the laws.

(defn- edge-paths
  "[[outcome [[path value] ..]] ..] of fn step, with edges: the code paths
  that pass a value on along each edge and the closed form of it, the
  value after the tag, the result itself for a step read by predicates,
  or, where step calls the next step in its own code, the argument the
  call passes; {:unknown why} for an edge writ cannot read so."
  [{:keys [e defns preds] :as ctx} step edges]
  (let [ps (returns/step-returns (:target e) step defns {:steps (step-fns e)})
        open (first (filter :open ps))
        chained (bh/chained? ctx step)]
    (for [o (sort-by str (keys edges))
          :let [t (get edges o)
                hops (when (and chained (symbol? t) (not (nested? t))) (seq (bh/code-hops ctx step t)))
                own (if (get preds step) ps (filter #(= o (tagged-as (keys edges) (:tag %))) ps))]]
      [o (cond
           (some :unstated hops) {:unknown (:unstated (first (filter :unstated hops)))}
           hops (for [h hops] [{:closed (:arg h) :conds (:conds h)} (:arg h)])
           open {:unknown (str "a return path of its code is not read: " (returns/show-path open))}
           (get preds step) (for [p own] [p (:closed p)])
           :else (for [p own :let [c (:closed p)]]
                   [p (if (and (vector? c) (= 2 (count c))) (second c) ::none)]))])))

(defn- step-frame
  "{outcome {:frame f :paths [[path f] ..]}} of fn step, with edges, its
  input of shape in."
  [{:keys [defns] :as ctx} step edges in]
  (let [[param :as ps] (returns/params-of defns step)]
    (when (= 1 (count ps))
      (into (sorted-map-by #(compare (str %1) (str %2)))
            (for [[o pvs] (edge-paths ctx step edges)]
              [o (if (:unknown pvs)
                   {:frame pvs :paths []}
                   (let [fps (for [[p v] pvs]
                               [p (if (= ::none v)
                                    {:whole "it passes on no value of the input, a tag alone or several items"}
                                    (chain/frame-of param in v (returns/readable (:names p) v)))])]
                     {:frame (if (seq fps) (chain/join-frames (map second fps)) {:keys #{}})
                      :paths (vec fps)}))])))))

(defn frames
  "{step {outcome {:frame f :paths [[path f] ..]}}} of the fn steps of
  behaviour spec ctx: what each changes of the map it is given, per
  outcome (writ.spec.behaviour-chain/frame-of), against the shape writ
  infers for what reaches it."
  [{:keys [e] :as ctx}]
  (let [{:keys [in]} (if-let [d (:shapes ctx)] @d (bh/edge-shapes ctx))]
    (into {} (for [[step edges] (:behaviour-graph e)
                   :when (contains? (step-fns e) step)
                   :let [f (step-frame ctx step edges (get in step))]
                   :when f]
               [step f]))))

(defn- frame-errors
  "Each `changes` cap of ctx's spec that the code's frame breaks: the
  step changes a key the cap does not let it, on a path that names it."
  [{:keys [e]} fs]
  (for [{:keys [kind all by] st :step} (:behaviour-step-laws e)
        :when (and (= :changes kind) (contains? fs st))
        :let [edges (into {} (:behaviour-graph e))]
        [o cs] (if by (sort-by (comp str key) by) (for [o (sort-by str (keys (get edges st)))] [o all]))
        :let [{:keys [frame paths]} (get-in fs [st o])
              bad (when (:keys frame) (chain/outside cs (:keys frame)))]
        :when (seq bad)
        :let [[p] (first (filter (fn [[_ f]] (some (set (:keys f)) bad)) paths))]]
    (str "`changes " st "` lets it change only " (chain/shown-keys cs) " when it gives " o
         ", but its code changes " (chain/shown-keys bad) ": " (chain/path-shown p))))

(defn- arrivals-of
  "[[source shape] ..] of what reaches step in ctx's graph, each the
  shape of the keys it may have (iface/*may*): :in for the first step,
  and per edge into it the value its step hands on; nil where a step
  nothing reaches."
  [{:keys [e] :as ctx} may step]
  (let [{:keys [in values]} may]
    (concat
      (when (= step (ffirst (:behaviour-graph e))) [[":in" (or (broute/entry-type e) 'Any)]])
      (for [[s edges] (:behaviour-graph e)
            :when (contains? in s)
            [o t] (sort-by (comp str key) edges)
            :when (some #{step} (bgraph/targets t))]
        [(str (if (bgraph/join-step? s) (bgraph/join-shown e s) s) "'s " o)
         (binding [iface/*may* true] (bh/carried ctx s step (get in s) (get values [s o])))]))))

(defn- tuple? [t] (and (seq? t) (= 'Tuple (first t))))

(defn- shaped?
  "Is shape t one whose keys writ knows: a map, no value, or a Tuple,
  what a join passes on?"
  [t]
  (or (map? t) (= 'Unit t) (tuple? t)))

(defn- brings
  "Does a value of shape t bring k, a key or [i key], key of item i:
  true, false, or nil when writ cannot tell."
  [t k]
  (if (vector? k)
    (let [[i kk] k
          item (when (tuple? t) (nth (rest t) i nil))]
      (cond (= 'Unit t) false
            (map? item) (contains? item kk)
            (and (tuple? t) (>= i (count (rest t)))) false
            :else nil))
    (cond (map? t) (contains? t k)
          (or (= 'Unit t) (tuple? t)) false
          :else nil)))

(defn- lacks
  "The sources of arrivals that bring no key k (or [i key]), when writ
  knows of every one whether it brings it and none does; else nil."
  [arrivals k]
  (when (and (seq arrivals)
             (every? (fn [[_ t]] (false? (brings t k))) arrivals))
    (map first arrivals)))

(defn- shown-arrivals [arrivals]
  (str/join "; " (for [[s t] arrivals] (str s " passes on " (if (= 'Unit t) "no value" (pr-str t))))))

(defn- shown-read
  "Key k a step reads, as a message says it: :k, or :k of item i."
  [k]
  (if (vector? k) (str (second k) " of item " (first k)) (str k)))

(defn- read-errors
  "Each key a fn step of ctx reads that nothing reaching it brings."
  [{:keys [e defns] :as ctx} may]
  (for [[step] (:behaviour-graph e)
        :when (contains? (step-fns e) step)
        :let [[param :as ps] (returns/params-of defns step)]
        :when (= 1 (count ps))
        :let [arrivals (arrivals-of ctx may step)
              rs (chain/reads param (returns/step-returns (:target e) step defns {:steps (step-fns e)}))]
        [k p] (sort-by (comp str key) rs)
        :when (lacks arrivals k)]
    (str "step `" step "` reads " (shown-read k) " of its input, but nothing that reaches it brings "
         (if (vector? k) "it" k) ": " (shown-arrivals arrivals) "; it reads it in " (chain/path-shown p))))

(defn- nested-in-errors
  "Each key of a nested step's :in that nothing reaching it brings."
  [{:keys [e] :as ctx} may]
  (for [[step] (:behaviour-graph e)
        :when (nested? step)
        :let [in-t (broute/entry-type (second (spec-of step)))
              arrivals (arrivals-of ctx may step)]
        :when (map? in-t)
        [k t] (sort-by (comp str key) in-t)
        :when (and (not (prop/opt-type? t)) (lacks arrivals k))]
    (str "`" step "` takes " k ", by its :in, but nothing that reaches it brings " k ": "
         (shown-arrivals arrivals))))

(defn chain-errors
  "What is wrong with behaviour spec ctx's data chain, read from its
  code: a `changes` cap its frame breaks, a key a step reads or a nested
  spec's :in needs that nothing reaching it brings."
  [ctx]
  (let [may (binding [iface/*may* true] (bh/edge-shapes (dissoc ctx :shapes)))]
    (vec (concat (frame-errors ctx (frames ctx))
                 (read-errors ctx may)
                 (nested-in-errors ctx may)))))

(defn step-reads
  "{step {:keys [k ..] :unshaped [source ..]}} of the fn steps of
  behaviour spec ctx: the keys of its input each reads, and the edges
  into it whose value has no shape writ knows, so that its reads are not
  checked against them."
  [{:keys [e defns] :as ctx}]
  (let [may (binding [iface/*may* true] (bh/edge-shapes (dissoc ctx :shapes)))]
    (into {} (for [[step] (:behaviour-graph e)
                   :when (contains? (step-fns e) step)
                   :let [[param :as ps] (returns/params-of defns step)]
                   :when (= 1 (count ps))
                   :let [rs (chain/reads param (returns/step-returns (:target e) step defns {:steps (step-fns e)}))]]
               [step {:keys (vec (sort-by str (keys rs)))
                      ;; an arrival writ cannot tell brings a key the step reads
                      :unshaped (vec (for [[src t] (arrivals-of ctx may step)
                                           :when (if (seq rs)
                                                   (some #(nil? (brings t %)) (keys rs))
                                                   (not (shaped? t)))]
                                       src))}]))))

;; --- what check reads of the code, for check and for the plan ------------------------

(defn code-reading
  "What a check reads of behaviour spec e's code, given the names of the
  target's defns: {:errors [msg]} for what is wrong with the graph, the
  outcomes its steps return or the routing between them, in that order,
  each stopping the next, then its data chain (chain-errors); else
  {:errors [] :open [..] :routing r}, :open
  the steps whose outcomes the code does not show (bh/outcome-reading)."
  [e defn-names & [spec-ns]]
  (let [errs (seq (concat (graph-errors e defn-names) (when spec-ns (benv/set-errors spec-ns e))))
        defns (when (and (not errs) (:behaviour-graph e)) (broute/defns-of e))
        reading (when defns (bh/outcome-reading e defns (refines-of e)))
        routed (when (and defns (empty? (:errors reading))) (bh/routing e defns))
        chained (when (and routed (empty? (:errors routed))) (chain-errors (bh/law-ctx e defns routed)))
        stated (when (and routed (empty? (:errors routed)) (empty? chained)) (concat (bvars/var-errors spec-ns e) (induction/errors e) (liveness/errors e)))]
    (cond errs {:errors (vec errs)}
          (seq (:errors reading)) {:errors (vec (:errors reading))}
          (seq (:errors routed)) {:errors (vec (:errors routed))}
          (seq chained) {:errors chained}
          (seq stated) {:errors (vec stated)}
          :else {:errors [] :open (vec (:open reading)) :routing routed :defns defns})))

;; --- the plan: what check reads, gathered for writ.spec.behaviour-plan -----------------

(defn- pattern-plan
  "Each temporal pattern of e as the plan shows it: {:name :form :how
  :why :run}, read with ctx when there is code, else by the graph alone."
  [e ctx]
  (temporal/plan-items (if ctx
                         (bh/pattern-readings ctx)
                         (temporal/readings {:named (pattern-names e)
                                             :analysis-of #(try (pattern-analysis e %) (catch Throwable _ {:verdict :law}))}))))

(defn- graph-loops
  "The loops of e's graph, each [cycle passes? root at?]: passes? when
  every edge on it passes on its input unchanged (bh/passes-on?), root the
  step on it what comes round is composed from (bh/loop-roots), or nil, and
  at? whether the root has an `at`, its invariant."
  [e ctx]
  (let [es (bh/step-edges e)
        cycles (distinct (keep #(find-cycle es %) (map first (:behaviour-graph e))))
        passes? (fn [[a b]] (some (fn [[s o t]] (and (= s a) (= t b) (not (nested? a)) (bh/passes-on? ctx a o))) es))]
    (for [c (vals (into {} (map (fn [c] [(set c) c]) cycles)))
          :let [roots (when ctx (bh/loop-roots ctx))]]
      (let [root (first (filter #(contains? roots %) c))]
        [c (boolean (and ctx (every? passes? (map vector c (rest c)))))
         root (boolean (and root (bh/invariant ctx root)))]))))

(defn- describe-step
  "Step at index i of the graph, with edges, as describe gives it."
  [spec-ns e ctx depth [i [step edges]]]
  (let [gname (graph-name e)
        join? (bgraph/join-step? step)
        wait? (env/wait-step? e step)
        ctx (when-not wait? ctx)
        r (when ctx (if join? (bh/join-reach ctx step) (bh/reach-of ctx i step)))
        laws (when ctx
               (concat (cond (nested? step) (:laws (bh/nested-laws spec-ns ctx depth [i [step edges]]))
                             join? (bh/join-laws spec-ns ctx depth step edges)
                             :else (bh/step-laws spec-ns ctx depth [i [step edges]]))
                       (filter #(str/starts-with? (str (:name %)) (str gname ":" step "#route"))
                               (broute/route-laws ctx))))]
    {:step step :i i :nested? (nested? step) :wait? wait? :edges edges :reach r :laws (vec laws)
     :items (into {} (map (juxt :name identity)) (concat (bh/step-law-items e gname step) (when ctx (bh/out-items ctx step))))
     :notes (if (and ctx (not (:none r)) (not join?))
              (let [[closure] (bh/step-props nil ctx step r 1)]
                (vec (:notes (bh/step-law-laws nil ctx 1 step edges r closure))))
              [])
     :chained? (boolean (and ctx (not join?) (bh/chained? ctx step)))
     :run-outcomes (when ctx (bh/run-outcomes ctx step))
     :frame (when ctx (into (sorted-map-by #(compare (str %1) (str %2)))
                            (for [[o {:keys [frame]}] (get @(:frames ctx) step)] [o frame])))
     :reads (when ctx (get @(:reads ctx) step))}))

(defn describe
  "What check reads of behaviour spec e of spec-ns, gathered for its plan,
  and nothing run: {:gname :depth :errors [msg] :no-code? :interface
  (bh/interface-shapes) :in-type (broute/entry-type) :defns :routing
  :steps [{:step :i :nested? :edges :reach (bh/reach-of) :laws :items (the
  step law items by name) :notes :chained? :run-outcomes}] :graph-loops
  [[cycle passes?]] :code-loops [[fn (returns/loop-bound)]] :patterns
  [{:name :form :how :why :run}]}.  With no
  code, or static errors, the steps carry no reach and no laws."
  [spec-ns e]
  (let [defn-names (try (set (keys (returns/target-defns (:target e)))) (catch Throwable _ nil))
        cr (if defn-names (code-reading e defn-names spec-ns) {:errors (bh/spec-errors e (refines-of e))})
        ctx (when (and defn-names (empty? (:errors cr)) (broute/entry-type e))
              (let [c (assoc (bh/law-ctx e (:defns cr) (:routing cr)) :spec-ns spec-ns)]
                (assoc c :frames (delay (frames c)) :reads (delay (step-reads c)))))
        depth (bh/depth-of e {})
        routed (:routing cr)
        loop-fns (when ctx (distinct (concat (when (= :driver (:kind routed)) [(:fn routed)])
                                             (sort (step-fns e)))))]
    {:gname (graph-name e) :depth depth :errors (vec (:errors cr)) :no-code? (nil? defn-names)
     :interface (if ctx @(:interface ctx) (bh/interface-shapes {:e e}))
     :in-type (broute/entry-type e)
     :defns (:defns cr) :routing routed
     :route-laws (when ctx (mapv :name (broute/route-laws ctx)))
     :steps (mapv #(describe-step spec-ns e ctx depth %) (map-indexed vector (:behaviour-graph e)))
     :graph-loops (graph-loops e ctx)
     :patterns (pattern-plan e ctx)
     :code-loops (vec (for [f loop-fns
                            :let [b (returns/loop-bound (:target e) f (:defns cr))]
                            :when b]
                        [f b]))}))
