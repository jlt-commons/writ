(ns writ.spec.action-model
  "An action property, [][A]_v (writ.spec.action), in a spec that asks for a model check
  (writ.spec.model-check): the search's reachable set R is the certificate, as it is
  for an invariant.  Its laws, `g#model:temporal:n:tr`, say that from each state of R
  at a transition's start, every way the transition goes reaches a state of R, and
  that the step meets [A]_v: R is closed under Next (the first step's R is all of its
  type, so Init ⊆ R), and each step from R meets [A]_v, so □[A]_v holds of every
  behaviour.  The kernel checks that composition over the same transition system as
  the induction's (writ.lean.action, R for T: each law is both of K_i and O_i there).

  A step of the search's graph that breaks [A]_v is a violation, shown as the run to
  it; a search a bound cut leaves the property tested by the state search alone.

  With vars a state of R is its value and the vars, and A and the view read the vars
  before the step (the law's binders, or the vars the first step starts with) and after
  it, as the induction's laws do (writ.spec.action-proof).  A fork whose branches update
  the vars, or take events, is its interleavings, as the invariant's certificate has it:
  R at each position where every branch is, and A and the view there read the branch
  that moved last (writ.spec.action-proof/focused).
  Without a model check the property's proof is the induction's
  (writ.spec.action-proof)."
  (:require [clojure.string :as str]
            [writ.evidence :as evidence]
            [writ.spec.action :as action]
            [writ.spec.action-proof :as ap]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec.behaviour-run :as brun]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.liveness-par :as par]
            [writ.spec.model-check :as mc]
            [writ.spec.model-search :as ms]
            [writ.trace :as trace]))

(defn- action? [p] (= :always-action (get-in p [:formula :kind])))

(defn- complete?
  "Did the model check's search g see every reachable state?"
  [g]
  (not (or (:refused g) (mc/bound g) (= :found (get-in g [:termination :kind])))))

(defn- law-name [ctx p tr suffix] (symbol (str (:gname ctx) "#model:temporal:" (:name p) ":" (:id tr) suffix)))

(defn- positions
  "The positions of e's states (writ.spec.action-proof/positions), a step of a fork of fs
  replaced by the fork's positions."
  [e fs]
  (let [on-branch (set (mapcat #(apply concat (:regions %)) fs))]
    (into (vec (remove on-branch (ap/positions e))) (mapcat par/positions-of fs))))

(defn certificate
  "The laws of action property p's certificate from graph g: {:transitions [{:tr :nb
  :laws [..]} | {:tr :unstated why}]}.  For transition tr, R at each position, and at
  tr's target the step from `in` meeting [A]_v too."
  [{:keys [e] :as ctx} p g0]
  (let [first-step (ffirst (:behaviour-graph e))
        ;; a fork whose branches update the vars, or take events, as its interleavings
        ;; (writ.spec.model-check/par-forks): R at its positions, every branch's value
        fs (mc/par-forks ctx)
        g (mc/lifted g0 fs)
        vs0 (ms/initial-vars e)
        chunk (or (:chunk (mc/options e)) mc/default-chunk)
        at (fn [pos drop?] (mc/r-at e g pos chunk drop? vs0))
        target (fn [pos] (at pos (= pos first-step)))
        f (:formula p)
        ;; the vars before the step: the law's binders over a block of R, or those the
        ;; first step starts with in its law over every input
        pre-of (fn [how] (when vs0 (if (= :scan how) (list 'quote vs0) (ap/vars-map e))))
        J-of (fn [tr how]
               (fn [pos] (vec (concat (when-let [m (mc/member-pred e (:R (target pos)) (= pos first-step) vs0 how)] [m])
                                      (when (= pos (:to tr))
                                        [(if vs0
                                           (list 'fn '[s__act v__act] (ap/ok-form f (:from tr) (:to tr) 's__act (pre-of how) 'v__act))
                                           (list 'fn '[s__act] (ap/ok-form f (:from tr) (:to tr) 's__act)))])))))
        k {:ctx ctx :inv {:name (:name p)} :g g :chunk chunk :vs0 vs0 :at at :target target
           :kws (map (comp keyword str first) (bvars/declared e))
           :law (fn [tr suffix prop explain]
                  {:name (law-name ctx p tr suffix)
                   :kind :certificate
                   :oid (str "behaviour.model." (:gname ctx) ".temporal." (:name p) "." (str/replace (str (:id tr) suffix) ":" "."))
                   :prop prop :explain explain :certificate true})
           :where (fn [tr] (str "from each state the search reached at `" (:from tr) "`, the transition " (:id tr)
                                " must reach one it reached too, by a step that meets `" (:name p) "`, " (pr-str (:form p))))}]
    {:positions (positions e fs)
     :transitions
     (vec (for [tr (mc/transitions-of ctx fs)
                :let [why (or (mc/unstated ctx first-step tr)
                              (when (= :agent (:kind tr))
                                (str "agent `" (:agent tr) "` runs its actions between the steps, which an action"
                                     " property's certificate does not state yet")))
                      k (assoc k :J (J-of tr :scan) :Jw-of #(J-of tr %))]]
            (cond
              why {:tr tr :unstated why}
              (and (= first-step (:from tr)) (not (:inputs (mc/options e)))) (mc/first-step-laws k tr)
              :else (let [src (at (:from tr) false)]
                      {:tr tr :nb (:nb src) :laws (mc/block-laws k tr src "")}))))}))

(defn spec-laws
  "The laws of e's action properties: the certificate's where e asks for a model check
  whose search saw every state, else the induction's."
  [ctx e]
  (let [ps (filter action? (:behaviour-temporals e))]
    (cond
      (empty? ps) []
      (not (mc/declared? e)) (ap/spec-laws ctx e)
      :else (let [g (mc/search (:spec-ns ctx) e)]
              (if (complete? g)
                (vec (for [p ps, t (:transitions (certificate ctx p g)), l (:laws t)] l))
                [])))))

(defn- whole? [p] (nil? (get-in p [:formula :keep])))

(defn- certificates-of
  "Per action property of spec-ns's e that the model check's certificate states (a search
  that saw every state, every transition stated), the certificate as the kernel builds it
  (writ.lean.action/certificate!): {:key [:action name] :kind :action :G :ps :ts :whole?
  :hyps}, hyps per obligation of the system, K_i of each transition then O_i, what
  discharges it: transition i's laws, both, a transition's blocks with their template as
  templates gives them."
  [spec-ns e templates]
  (let [ps (filter action? (:behaviour-temporals e))]
    (when (and (seq ps) (mc/declared? e))
      (let [g (mc/search spec-ns e)
            ctx (assoc ((requiring-resolve 'writ.spec.behaviour/law-ctx) e) :spec-ns spec-ns)]
        (when (complete? g)
          (vec (for [p ps
                     :let [{:keys [positions transitions]} (certificate ctx p g)
                           ts (mapv #(select-keys (:tr %) [:from :to]) transitions)]
                     :when (not-any? :unstated transitions)
                     :let [parts (mc/discharges templates transitions)]]
                 {:key [:action (:name p)] :kind :action
                  :G ((requiring-resolve 'writ.lean.action/system-name)
                      (str (:target e) "." (:name p)) [positions ts (whole? p) :action-st])
                  :ps positions :ts ts :whole? (whole? p)
                  :hyps (into parts parts)})))))))

(defn kernel-certificates
  "The certificates of spec-ns's e's action properties the kernel builds over the laws'
  theorems (certificates-of), a transition's blocks by their template, read as the check
  reads a law (qualify)."
  [spec-ns e qualify]
  (certificates-of spec-ns e (mc/templates-of qualify)))

(defn certificate-shapes
  "What a check of spec-ns's e certifies of its action properties by the kernel, as a
  bundle's kernel evidence must record it: [{:property name :system G :obligations parts}]."
  [spec-ns e]
  (vec (for [{:keys [key G hyps]} (certificates-of spec-ns e identity)]
         {:property (second key) :system G :obligations (mc/obligation-parts hyps)})))

;; --- a step of the search that breaks it -------------------------------------------------------

(defn- node [{:keys [step value vars]}] (action/node step value vars))

(defn bad-step-trace
  "The run of graph g to the first step (in the order of g's edges) that breaks action
  property p, as a writ.trace of kind :violation, or nil."
  [spec-ns g p]
  (let [ok? (action/step-ok-fn (:formula p) #(brun/pred-fn (symbol spec-ns) %))
        st #(nth (:states g) %)]
    (when-let [{:keys [from to label]} (first (filter #(not (ok? (node (st (:from %))) (node (st (:to %))))) (:edges g)))]
      (let [{s :step v :value vs :vars} (st to)
            ;; the vars after the step, on the two positions it adds, by name
            on (fn [m] (into m (for [[k x] vs] [(symbol (name k)) x])))
            mv (on (cond-> {:kind :outcome :step (:step label) :v v}
                     (:env label) (assoc :outcome (:event label) :env true)
                     (not (:env label)) (assoc :outcome (:outcome label))
                     (:with label) (assoc :with (:with label))))
            arrive (on (if (keyword? s) {:kind :end :out s :v v} {:kind :step :step s :v v}))]
        (trace/trace {:source :model-check :kind :violation :spec (symbol spec-ns) :reachable true
                      :property (:name p) :states (count (:states g))
                      :breaks (cond-> {:before (:value (st from)) :after v}
                                (seq (:vars g)) (assoc :vars {:before (:vars (st from)) :after (:vars (st to))}))}
                     (trace/states-of (conj ((:path g) from) mv arrive))
                     {:vars (:vars g)})))))

;; --- the verdict --------------------------------------------------------------------------------

(defn- kernel-verdict
  "The kernel's check of an action property's certificate c (writ.lean.action/certificate!,
  built with the laws), given its laws' results rs: c, when it is checked and so is every
  law it rests on; or why not."
  [c rs]
  (let [unchecked (remove evidence/kernel-checked? rs)]
    (cond (nil? c) {:status :not-checked :reason "the kernel built no certificate"}
          (not= :kernel-checked (:status c)) c
          (seq unchecked) (assoc c :status :not-checked
                                 :reason (str "the kernel checks the certificate (" (:certificate c) "), but not every law it rests on: "
                                              (str/join ", " (map :law unchecked))))
          :else c)))

(defn- kernel-of
  "The kernel's check of action property p, its certificate c's laws' results rs: the
  certificate the kernel built with the laws (kernel-verdict), or without it (no kernel, or
  a law it did not check), the composition alone, its coverage writ's (coverage-problems)."
  [{:keys [e] :as ctx} p c rs]
  (let [cert (when-let [certs (:kernel-certificates ctx)] (kernel-verdict (get certs [:action (:name p)]) rs))]
    (if (= :kernel-checked (:status cert))
      cert
      (cond-> (ap/kernel-system e p {:ps (:positions c) :ts (mapv #(select-keys (:tr %) [:from :to]) (:transitions c))
                                     :whole? (whole? p)}
                                (:kernel-opts ctx))
        cert (assoc :certificate-not-checked (:reason cert))))))

(defn- summary
  [{:keys [e spec-ns] :as ctx} p by-name basis search-law]
  (let [g (mc/search spec-ns e)
        search (get by-name search-law)
        bad (when-not (:refused g) (bad-step-trace spec-ns g p))
        c (when (complete? g) (certificate ctx p g))
        laws (mapcat :laws (:transitions c))
        rs (map #(get by-name (:name %)) laws)
        why (vec (concat
                   (cond (:refused g) [(str "the model check refused: " (:refused g))]
                         (mc/bound g) [(str "the model check's search is cut: " (:why (mc/bound g)))]
                         (not c) ["the model check's search stopped at a state that breaks an invariant"])
                   (keep :unstated (:transitions c))
                   (when c (mc/coverage-problems c))
                   (ap/law-reasons rs)
                   (:unproved basis) (:capped basis)
                   (when (:inputs (mc/options e))
                     [(str "the search started from the :inputs given, not from every input of the first step `"
                           (ffirst (:behaviour-graph e)) "`")])))
        ;; the kernel's certificate, built over the laws' theorems in their session
        ;; (writ.lean.clj-model.laws/check-laws), which checks each transition's laws cover
        ;; R at its start; coverage-problems decides writ's verdict without it
        kernel (when (and c (empty? why) (not bad)) (kernel-of ctx p c rs))
        reasons (cond-> why
                  (and kernel (not= :kernel-checked (:status kernel)))
                  (conj (str "the kernel did not check the composition: " (ind/kernel-reason kernel))))
        v (if bad :violated (ap/verdict search kernel reasons))]
    (cond-> {:property (:name p) :formula (:form p) :verdict v :route :model-check
             :search search-law :states (count (:states g))
             :obligations (vec (for [[l r] (map vector laws rs)]
                                 (cond-> {:law (:name l) :status (:status r)}
                                   (:kernel r) (assoc :kernel (get-in r [:kernel :status])))))
             :reasons (if (= :proved v) [] reasons)
             :routing (select-keys basis [:laws :capped :about])}
      bad (assoc :trace bad)
      kernel (assoc :kernel kernel))))

(defn results-of
  "The summary of action property p of ctx's spec, its :text among its keys: by the
  model check's certificate where the spec asks for one, else by induction."
  [{:keys [e] :as ctx} p by-name basis search-law]
  (if (mc/declared? e)
    (let [s (summary ctx p by-name basis search-law)]
      (assoc s :text (ap/verdict-text s)))
    (ap/results-of ctx p by-name basis search-law)))
