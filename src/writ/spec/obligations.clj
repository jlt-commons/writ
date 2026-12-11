(ns writ.spec.obligations
  "Obligations and records: laws that contradict, the obligations a
  spec states, the record of a check, and what weakens it."
  (:require [clojure.set :as set]
            [clojure.walk :as walk]
            [clojure.string :as str]
            [writ.book :as book]
            [writ.hash :as hash]
            [writ.solve :as solve]
            [writ.law :as lw]
            [clojure.test.check.generators :as gen]
            [writ.spec.surface :refer [fail! registry source-url subst-var]]
            [writ.spec.prop :refer [desugar]]
            [writ.spec.laws :refer [leading-foralls qualify test-law]]
            [writ.spec.static :refer [refines-of]]
            [writ.spec.calls :refer [reach-path wide-graph]]
            [writ.spec.graph :refer [ensures-laws graph-edges graph-obligations total-laws]]
            [writ.spec.plan :refer [sig-str]]
            [writ.spec.behaviour :refer [behaviour-laws pattern-obligations]]
            [writ.spec.behaviour-graph :refer [graph-name]]
            [writ.spec.instrument :refer [assumed-var]]))

;; --- obligations and records ------------------------------------------------------

;; --- laws that contradict ---------------------------------------------------------

(defn- calls-of
  "The distinct calls in form to fns in the set fs."
  [form fs]
  (set (filter #(and (seq? %) (contains? fs (first %))) (tree-seq coll? seq form))))

(defn- has-term? [form t] (some #(= t %) (tree-seq coll? seq form)))

(defn- linear-term
  "The writ.solve term for the op named op over the terms ts (all? when
  none is nil), or nil when it is not linear arithmetic."
  [op ts all?]
  (case op
    "+" (when all? (into [:+] ts))
    "-" (when all? (if (next ts) (into [:-] ts) [:neg (first ts)]))
    "inc" (when all? [:+ (first ts) 1])
    "dec" (when all? [:- (first ts) 1])
    "*" (when (and all? (= 2 (count ts)))
          (let [[a b] ts]
            (cond (int? a) [:* a b] (int? b) [:* b a])))
    nil))

(defn- ->formula
  "form as a writ.solve formula (or term, with `term?`) over the variable
  y standing for the call c: each part without c is evaluated by ev, so
  what is left is linear arithmetic and logic around c.  nil when some
  part is outside that."
  [form c ev term?]
  (letfn [(t [f]
            (cond
              (= f c) 'y
              (not (has-term? f c)) (let [v (ev f)] (when (int? v) v))
              (and (seq? f) (symbol? (first f)))
              (let [[op & xs] f, ts (map t xs), all? (every? some? ts)]
                (linear-term (name (first f)) ts all?))
              :else nil))
          (p [f]
            (cond
              (not (has-term? f c)) (boolean (ev f))
              (and (seq? f) (symbol? (first f)))
              (let [op (name (first f)), xs (rest f)]
                (case op
                  ("and" "or") (let [ps (map p xs)] (when (every? some? ps) (into [(keyword op)] ps)))
                  "not" (when-let [q (p (first xs))] [:not q])
                  "=>" (let [[a b] (map p xs)] (when (and (some? a) (some? b)) [:=> a b]))
                  ("=" "<" "<=" ">" ">=" "not=")
                  (let [ts (map t xs)]
                    (when (and (every? some? ts) (< 1 (count ts)))
                      (if (= "not=" op) [:not (into [:=] ts)] (into [(keyword op)] ts))))
                  nil))
              :else nil))]
    (if term? (t form) (p form))))

(defn- law-call-shape
  "Law {:name :prop} as {:name :binders :body :call} when its body makes
  just one call to a fn in signed, or nil."
  [signed {:keys [name prop]}]
  (let [[bs body] (leading-foralls (desugar prop))
        cs (calls-of body signed)]
    (when (and (seq bs) (= 1 (count cs))
               (= 1 (count (set (map first cs)))))
      {:name name :binders bs :body body :call (first cs)})))

(defn- contradiction-pairs
  "Pairs [a b] of law shapes, a failing, b about the same fn and calling
  it on exactly its own binders."
  [shapes status]
  (for [a shapes :when (= :failed (status (:name a)))
        b shapes :when (and (not= (:name a) (:name b))
                            (= (first (:call a)) (first (:call b))))
        :let [bargs (rest (:call b)) bvars (set (map first (:binders b)))]
        :when (and (= (count bargs) (count (rest (:call a))))
                   (every? bvars bargs) (apply distinct? bargs)
                   (= bvars (set bargs)))]
    [a b]))

(defn- at-values
  "form with each binder of bs replaced by the quoted value in vals."
  [form bs vals]
  (reduce (fn [f [[x] v]] (subst-var f x (list 'quote v)))
          form (map vector bs vals)))

(defn- results-contradict?
  "Do laws a and b, a at the values vals and b at the argument values
  argv of a's call, ask for results of that one call no Int (or Nat, by
  ret) meets, by the solver's checked certificate?"
  [ev ret a b vals argv]
  ;; one call, f of the argument values, stands in both laws
  (let [c (apply list (first (:call a)) (map #(list 'quote %) argv))
        body-a (walk/prewalk-replace {(at-values (:call a) (:binders a) vals) c}
                                     (at-values (:body a) (:binders a) vals))
        body-b (at-values (:body b) (map vector (rest (:call b))) argv)
        safe-ev #(try (ev %) (catch Throwable _ :writ.spec/none))
        fa (->formula body-a c safe-ev false)
        fb (->formula body-b c safe-ev false)]
    (when (and (some? fa) (some? fb))
      (let [form [:and fa fb (if (= 'Nat ret) [:>= 'y 0] true)]
            res (try (solve/check form {'y :int} {:budget 2000}) (catch Throwable _ nil))]
        (and (= :unsat (:result res))
             (try (solve/verify form {'y :int} (:certificate res)) (catch Throwable _ false)))))))

(defn- contradiction-values
  "The i-th generated values of law a's binders when laws a and b
  contradict there, or nil."
  [ev gen-of seed ret a b i]
  (let [vals (mapv (fn [[_ t] j] (gen/generate (gen-of t) (min 30 (* 2 i)) (+ seed (* 97 i) j)))
                   (:binders a) (range))
        argv (try (mapv ev (rest (at-values (:call a) (:binders a) vals)))
                  (catch Throwable _ nil))]
    (when (and argv (results-contradict? ev ret a b vals argv))
      vals)))

(defn contradictions
  "Pairs of laws no code could satisfy together.  For a failing law and
  another law about the same fn, each saying what one call of it returns,
  the call is replaced by an unknown result at generated inputs, every
  other part evaluated, and the solver asked whether any result meets
  both.  A pair is reported only with the solver's certificate that none
  does, checked, so it is never a guess from samples."
  [laws results signed ev gen-of rets seed]
  (let [status (into {} (map (juxt :law :status)) results)
        shapes (keep #(law-call-shape signed %) laws)
        order (into {} (map-indexed (fn [i l] [(:name l) i])) laws)
        found (for [[a b] (contradiction-pairs shapes status)
                    :let [ret (get rets (first (:call a)))]
                    :when (contains? '#{Int Nat} ret)
                    i (range 30)
                    :let [vals (contradiction-values ev gen-of seed ret a b i)]
                    :when vals]
                {:laws (mapv :name (sort-by #(order (:name %)) [a b]))
                 :at (zipmap (map first (:binders a)) vals)
                 :failing (:name a)
                 :call (:call a)})]
    (vec (vals (reduce (fn [m c] (if (contains? m (:laws c)) m (assoc m (:laws c) c))) (sorted-map) found)))))

(defn- names-in [form]
  (set (filter symbol? (tree-seq coll? seq form))))

(defn- graph-law-obligations
  "The obligations of graph g that its laws and its edges set."
  [e refs law-oids fns-of [gname :as g]]
  (concat
    (for [{:keys [name oid prop explain]} (graph-obligations g refs (:invariants e) (:contracts e))]
      {:id oid :kind (keyword (first (str/split oid #"\."))) :of gname :law name
       :fns (fns-of prop) :text explain})
    ;; an edge into plain types has no law: it is data flow, checked
    ;; against the signatures
    (for [{:keys [from f]} (graph-edges g)
          :let [id (str "edge." gname "." (name from) "." f)]
          :when (not (contains? law-oids id))]
      {:id id :kind :edge :of gname :fns (fns-of [f])
       :text (str "a " f " from " (name from) " gives a value of its targets' type")})))

(defn- graph-shape-obligations
  "The obligations of graph g that its start, final states, orderings,
  invariants and runs set."
  [e [gname m :as g]]
  (concat
    (when (:start m)
      [{:id (str "reach." gname) :kind :reach :of gname :fns #{}
        :text "every state is reached from the start"}])
    (when (vector? (:start m))
      [{:id (str "start." gname) :kind :start :of gname :fns #{}
        :text (str "the start " (pr-str (second (:start m))) " is in " (pr-str (first (:start m))))}])
    (when (and (:start m) (seq (:final m)))
      [{:id (str "final." gname) :kind :final :of gname :fns #{}
        :text (str "a final state (" (str/join ", " (map pr-str (:final m)))
                   ") is reached from every state, and every state it leaves is left")}])
    (for [[a b] (:never m)]
      {:id (str "never." gname "." (name a) "." (name b)) :kind :never :of gname :fns #{}
       :text (str (pr-str a) " never leads to " (pr-str b))})
    (for [[a b] (:before m)]
      {:id (str "before." gname "." (name a) "." (name b)) :kind :before :of gname :fns #{}
       :text (str (pr-str b) " is reached only through " (pr-str a))})
    (for [[g' st _ pred] (:invariants e) :when (= g' gname)]
      {:id (str "invariant." gname "." (name st)) :kind :invariant :of gname
       :fns #{} :text (pr-str pred)})
    (when (:runs m)
      [{:id (str "runs." gname) :kind :runs :of gname
        :fns (into (sorted-set) (map :f (graph-edges g)))
        :text (str (:runs m) " runs from the start keep to the graph and reach every final state")}])))

(defn obligations*
  "Every obligation of a registry entry, each {:id :kind :of :fns :text},
  and :law for one a law of the check decides."
  [e]
  (let [refs (refines-of e)
        signed (set (keys (:anns e)))
        fns-of (fn [form] (into (sorted-set) (filter signed) (names-in form)))
        glaws (concat (ensures-laws e) (total-laws e) (mapcat #(graph-obligations % refs (:invariants e) (:contracts e)) (:graphs e)))
        law-oids (set (keep :oid glaws))
        blaws (behaviour-laws nil e)]
    (vec (concat
           (for [{:keys [name prop]} (:laws e)]
             {:id (str "law." name) :kind :law :of name :law name :fns (fns-of prop) :text (pr-str prop)})
           (for [[f sig] (sort-by (comp str key) (:anns e))]
             {:id (str "signature." f) :kind :signature :of f :fns #{f} :text (sig-str sig)})
           (for [{:keys [name oid prop explain]} (ensures-laws e)]
             {:id oid :kind :ensures :of name :law name :fns (fns-of prop) :text explain})
           (for [{:keys [name oid explain] f :fn} (total-laws e)]
             {:id oid :kind :total :of name :law name :fns #{f} :text explain})
           (for [g (:graphs e)
                 o (concat (graph-law-obligations e refs law-oids fns-of g)
                           (graph-shape-obligations e g))]
             o)
           ;; the laws' names and texts are the spec's own; their props, which
           ;; name the spec namespace, are only read for the fns they call
           (for [{:keys [name oid prop explain]} blaws]
             {:id oid :kind :behaviour :of (graph-name e) :law name :fns (fns-of prop) :text explain})
           ;; a pattern the graph decides is no law, but still an obligation
           (let [ids (set (map :oid blaws))]
             (for [{:keys [id law text]} (pattern-obligations e) :when (not (contains? ids id))]
               {:id id :kind :behaviour-pattern :of (graph-name e) :law law :fns #{} :text text}))
           (for [f (distinct (map first (:flows e)))]
             {:id (str "flow." f) :kind :flow :of f :fns #{f} :text (str "the path data takes through " f)})
           (for [[f gs] (:calls e)]
             {:id (str "calls." f) :kind :calls :of f :fns #{f} :text (pr-str gs)})
           (for [[mname m] (:machines e)]
             {:id (str "machine." mname) :kind :machine :of mname :fns #{(:step m)}
              :text (str (:step m) " steps by the table")})
           (for [{:keys [id text blocking]} (:questions e)]
             {:id (str "question." id) :kind :question :of id :fns #{} :text text :blocking blocking})
           (for [[q sig] (sort-by (comp str key) (:assumes e))]
             {:id (str "assume." q) :kind :assumption :of q :fns #{} :text (sig-str sig)})
           (for [{:keys [name prop]} (:assumptions e)]
             {:id (str "assume." name) :kind :assumption :of name :fns #{} :text (pr-str prop)})))))

(defn obligations
  "Every obligation the spec sets, from the spec alone, as data an agent
  can track: [{:id :kind :of :fns :text} ...].  An id reads kind.subject:
  law.name, signature.f, edge.graph.state.f, step.graph.state.f.target,
  guard.graph.state.f (and .n for each clause), refused.graph.state.f,
  frame.graph.state.f, ensures.f,
  invariant.graph.state, reach.graph, start.graph, final.graph,
  never.graph.a.b, before.graph.a.b, runs.graph, behaviour.graph.step(.outcome),
  behaviour.graph.pattern.kind(.k),
  flow.f, calls.f,
  machine.m, question.q, assume.ns/f and assume.name.  :fns are the
  signed fns it names.  The target
  need not exist."
  [spec-ns]
  (require spec-ns)
  (obligations* (or (get @registry spec-ns) (fail! "`" spec-ns "` is not a spec namespace"))))

(defn obligation-status
  "What a check's report says of each obligation: :met, :failed,
  :unproved (it needs proof, and is only tested) or, for a question,
  :open or :blocking."
  [os {:keys [laws static graphs flows calls machines assumptions]}]
  (let [by-law (into {} (map (juxt :law :status)) laws)
        graph-ok (into {} (map (juxt :graph #(= :ok (:status %)))) graphs)
        ok-of (fn [rs k] (into {} (map (juxt k #(= :ok (:status %)))) rs))
        flow-ok (ok-of flows :fn) call-ok (ok-of calls :fn) machine-ok (ok-of machines :machine)
        held (into {} (map (juxt #(or (:fn %) (:assumption %)) #(= :held (:status %)))) assumptions)
        met #(if % :met :failed)]
    (vec (for [{:keys [id kind of law blocking]} os]
           (cond-> {:id id
                    :status (cond
                              law (case (get by-law law)
                                    (:proved :tested :evaluated :witnessed) :met
                                    :unproved :unproved
                                    :failed)
                              (= :question kind) (if blocking :blocking :open)
                              (= :assumption kind) (met (get held of))
                              (= :signature kind) (met (:ok static))
                              (= :flow kind) (met (get flow-ok of))
                              (= :calls kind) (met (get call-ok of))
                              (= :machine kind) (met (get machine-ok of))
                              :else (met (get graph-ok of)))}
                   law (assoc :law law))))))

(defn- source-hash [ns-sym]
  (try (hash/sha256 (slurp (source-url ns-sym))) (catch Throwable _ nil)))

(defn record-of
  "What a check found, as the record `attest` compares: the sources by
  their hashes, each law as written with the evidence it needs and got,
  each question and each obligation's status.  Nothing that varies from
  run to run with the same seed, such as the proof cache, is in it."
  [e spec-ns laws r level]
  (let [written (into {} (map (juxt :name :prop)) laws)]
    {:spec spec-ns
     :target (:target e)
     :ok (:ok r)
     :hashes (cond-> {:spec (source-hash spec-ns) :target (source-hash (:target e))}
               (:ns (:writ.spec/proof e)) (assoc :proof (source-hash (:ns (:writ.spec/proof e)))))
     :laws (vec (for [{:keys [law status evidence because] :as res} (:laws r)]
                  (cond-> {:law law :prop (get written law) :status status
                           :require (or (:require res) level)}
                    evidence (assoc :evidence evidence)
                    because (assoc :because because)
                    true (assoc :assumptions-used (vec (:assumptions-used res))))))
     :questions (mapv #(select-keys % [:id :text :blocking]) (:questions r))
     ;; what the proofs rest on, as written
     :assumptions (let [props (into {} (map (juxt :name :prop)) (:assumptions e))]
                    (vec (for [a (:assumptions r)]
                           (if (:fn a)
                             {:fn (:fn a) :sig (:sig a)}
                             {:assumption (:assumption a) :prop (get props (:assumption a))}))))
     :obligations (:obligations r)
     ;; each signature and refinement as written, so one loosened shows
     :anns (into (sorted-map) (for [[f sig] (:anns e)]
                                [f (cond-> {:params (:params sig) :ret (:ret sig)}
                                     (get (:contracts e) f) (assoc :contract (get (:contracts e) f)))]))
     :refines (into (sorted-map) (for [{:keys [name base pred]} (:refines e)]
                                   [name {:base base :pred pred}]))
     ;; each effect set as pinned, by the fn's qualified name
     :effects (into (sorted-map) (for [[f allowed] (:effects e)]
                                   [(if (namespace f) f (symbol (str (:target e)) (str f))) allowed]))}))

(defn law-weakenings
  "The laws of record old that record new has dropped, restated, or holds
  to less, or with less evidence, than old did."
  [old now]
  (let [rank {:total 2 :proved 2 :tested 1}
        ev-rank {:proof 2 :test 1}]
    (for [{:keys [law prop require evidence]} (:laws old)
          :let [n (get now law)
                what (cond
                       (nil? n) :removed
                       (not= prop (:prop n)) :restated
                       (< (rank (:require n) 0) (rank require 0)) :require-lowered
                       (< (ev-rank (:evidence n) 0) (ev-rank evidence 0)) :evidence-dropped)]
          :when what]
      (cond-> {:law law :what what}
        (= :restated what) (assoc :was prop :now (:prop n))))))

(defn assumptions-used-weakenings
  "The laws of record old that rest, in the later record, on assumptions
  they did not rest on."
  [old now]
  (for [{:keys [law assumptions-used]} (:laws old)
        :let [n (get now law)
              before (set assumptions-used)
              after (set (:assumptions-used n))
              what (when (and n (not= before after))
                     (if (set/subset? before after)
                       :assumptions-added
                       :assumptions-changed))]
        :when what]
    (cond-> {:law law :what what}
      (= :assumptions-changed what)
      (assoc :was assumptions-used :now (:assumptions-used n)))))

(defn obligation-weakenings
  "The obligations of record old, other than its laws, questions and
  assumptions, that record new no longer has."
  [old new law-ids]
  (let [ids (set (map :id (:obligations new)))]
    (for [{:keys [id law]} (:obligations old)
          :when (and (not (contains? ids id)) (not (contains? law-ids id))
                     ;; a law's own obligation is reported as the law
                     (not law)
                     (not (str/starts-with? id "question."))
                     ;; assuming less is no weakening
                     (not (str/starts-with? id "assume.")))]
      {:obligation id :what :removed})))

(defn assumption-weakenings
  "What record new assumes that record old did not, or assumes otherwise:
  when both records say which assumptions each law used, only those a law
  of new uses."
  [old new profiles?]
  (let [used-assumptions (set (mapcat :assumptions-used (:laws new)))
        assumption-id (fn [a]
                        (if (:fn a)
                          (str "assume." (:fn a))
                          (str "assume." (:spec new) "/" (:assumption a))))
        key-of #(or (:fn %) (:assumption %))
        before (into {} (map (juxt key-of identity)) (:assumptions old))]
    (for [a (:assumptions new)
          :let [k (key-of a) o (get before k)]
          :when (and (not= o a)
                     (or (not profiles?)
                         (contains? used-assumptions (assumption-id a))))]
      (cond-> {:what (if o :restated :added)}
        (:fn a) (assoc :fn k)
        (:assumption a) (assoc :assumption k)))))

(defn question-weakenings
  "The questions of record old that blocked and no longer do."
  [old new]
  (let [now-blocking (into {} (map (juxt :id :blocking)) (:questions new))]
    (for [{:keys [id blocking]} (:questions old)
          :when (and blocking (false? (get now-blocking id)))]
      {:question id :what :no-longer-blocking})))

(defn written-weakenings
  "The signatures and refinements of record old that record new has
  dropped or written otherwise."
  [old new]
  (concat
    (for [[f sig] (:anns old)
          :let [n (get (:anns new) f)]
          :when (not= sig n)]
      (cond-> {:ann f :what (if n :changed :removed) :was sig}
        n (assoc :now n)))
    (for [[nm r] (:refines old)
          :let [n (get (:refines new) nm)]
          :when (not= r n)]
      (cond-> {:refinement nm :what (if n :changed :removed) :was r}
        n (assoc :now n)))
    ;; an effect set gone, or allowing more than it did
    (for [[f was] (:effects old)
          :let [n (get (:effects new) f)]
          :when (or (nil? n) (seq (remove was n)))]
      (cond-> {:effects f :what (if n :widened :removed) :was was}
        n (assoc :now n)))))

(defn weakening-text
  "One line of what attest found weaker."
  [{:keys [law obligation question fn assumption ann refinement effects what was now]}]
  (str (cond law (str "law `" law "`")
             obligation (str "obligation " obligation)
             question (str "question `" question "`")
             ann (str "the ann of `" ann "`")
             refinement (str "refinement `" refinement "`")
             effects (str "the effects of `" effects "`")
             fn (str "the assumed signature of `" fn "`")
             assumption (str "assumption `" assumption "`")
             :else "the check")
       " is " (str/replace (name what) "-" " ")
       (when (and was now) (str ": was " (pr-str was) ", now " (pr-str now)))))

(declare reachable-from)

(defn- assumed-sig-result
  "What the spec's assumed signature sig of fn q came to: it fails when q
  is the target's own fn or does not resolve."
  [e target [q sig]]
  (cond
    (= (namespace q) (str target))
    {:fn q :sig sig :status :failed
     :why (str "the spec assumes a signature for `" q "`, the target's own fn: give it one with"
               " `ann`, and say what it does with laws, which are checked")}
    (nil? (assumed-var q))
    {:fn q :sig sig :status :failed
     :why (str "the spec assumes a signature for `" q "`, which does not resolve: require"
               " its namespace in the spec, and name it through an alias")}
    :else (cond-> {:fn q :sig sig :status :held}
            (get-in e [:writ.spec/components q]) (assoc :component (get-in e [:writ.spec/components q :spec]))
            (contains? (:writ.spec/prelude e) q) (assoc :prelude true))))

(defn- target-call-path
  "How qualified prop qp reaches a fn of target: [f] when it calls f
  itself, or the calls from one of the spec's helpers to it, through the
  project fns in graph (a delay); nil when it does not."
  [qp target graph]
  (let [of-target? #(and (symbol? %) (= (namespace %) (str target)))
        syms (filter symbol? (tree-seq coll? seq qp))]
    (or (some #(when (of-target? %) [%]) syms)
        (some (fn [h] (when (contains? @graph h)
                        (some #(reach-path @graph h %)
                              (filter of-target? (reachable-from @graph h)))))
              syms))))

(defn- assumption-law-result
  "What the spec's assumption law {:name :prop} came to, under env
  {:ctx :publics :interns :target :spec-ns :graph :trials :seed :max-size}:
  it fails when it calls the target, or when its trials fail."
  [{:keys [ctx publics interns target spec-ns graph trials seed max-size]} {:keys [name prop]}]
  (try
    (let [p (desugar prop)
          _ (lw/check-prop-shape! p)
          qp (qualify p #{} publics interns target spec-ns)
          ;; directly, or through the spec's helpers and the
          ;; project fns they call
          path (target-call-path qp target graph)]
      (if path
        {:assumption name :status :failed
         :why (str "assumption `" name "` calls `" (clojure.core/name (peek path)) "`, a fn of " target
                   (when (next path)
                     (str ", through " (str/join " -> " (cons (clojure.core/name (first path)) (rest path)))))
                   ": an assumption is about code writ does not check, and the target is"
                   " checked. Say what it does with a law")}
        (let [r (test-law ctx {:name name :prop qp} {:trials trials :seed seed :max-size max-size})]
          (if (= :failed (:status r))
            (assoc r :assumption name)
            ;; the seed its trials drew, so they can be run again alike
            (cond-> {:assumption name :status :held :prop qp :evidence (:status r)}
              (:seed r) (assoc :seed (:seed r)))))))
    (catch Throwable ex
      {:assumption name :status :failed :why (str "assumption `" name "`: " (or (ex-message ex) (str ex)))})))

(defn assumption-results
  "What each assumption came to, run while the assumed fns are wrapped:
  a signature needs its fn to resolve, outside the target; a law about
  them must not call the target, and is tested against the real fns.
  Each {:fn q :sig} or {:assumption name}, with :status :held or :failed
  and, when it failed, :why or a law's failure.  A law that held carries
  :prop, qualified, for the prover to cite, and the seed its trials drew.
  :seeds {name seed} runs a law's trials with the seed given it."
  [e ctx publics interns target spec-ns {:keys [trials seed max-size seeds]}]
  (let [forms-of #(book/read-forms (source-url %))
        graph (delay (try (wide-graph spec-ns (forms-of spec-ns) forms-of) (catch Throwable _ {})))
        env {:ctx ctx :publics publics :interns interns :target target :spec-ns spec-ns
             :graph graph :trials trials :seed seed :max-size max-size}]
    (vec (concat
           (for [qs (sort-by (comp str key) (:assumes e))]
             (assumed-sig-result e target qs))
           (for [a (:assumptions e)]
             (assumption-law-result (assoc env :seed (get seeds (:name a) seed)) a))))))

(defn- reachable-from
  "Every fn of graph g that f reaches through calls."
  [g f]
  (loop [todo (conj clojure.lang.PersistentQueue/EMPTY f), seen #{}]
    (if-let [x (peek todo)]
      (recur (into (pop todo) (remove seen (get g x))) (into seen (get g x)))
      seen)))
