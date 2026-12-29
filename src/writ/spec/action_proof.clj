(ns writ.spec.action-proof
  "An action property's proof, [][A]_v (writ.spec.action), by induction over the
  transitions, as an invariant's is (writ.spec.behaviour-induction, #104): a law per
  transition over the code, and the kernel's check that the laws make □[A]_v hold of
  every behaviour (writ.lean.action).

  The transitions are the ones an invariant's induction reads (each edge of a step's
  code, each event of an `on`), each law ranging over the type of the position it starts
  from (an ann, :in, or for an outcome in :out its type in :out), the region:

    g#temporal:n:keep:tr    from the region, the transition reaches a value of the
                            type of the position it goes to (T)
    g#temporal:n:act:tr     from the region, every way the transition goes reaches a
                            state out of the region, or one the step to which meets
                            A, or leaves the view as it was

  The region is T, the types, which the keep laws carry from the first state on, and J,
  the invariants :invariant names, assumed of every state: each must be proved itself
  (by induction or by a model check's certificate), as a ranking's region is.  A stutter
  keeps the state, so it needs no law.  The property is :proved only when every law is,
  the routing laws the transitions rest on are (the basis an invariant's induction has),
  the region's invariants are, and the kernel has checked the composition.  What writ
  cannot state leaves it :unproved, with the reason: a nested spec whose :out shape is no
  finite type or whose code may touch the vars, a position with no type or an event
  drawn from an infinite set.

  Steps at once (writ-c7d.83): an `all`'s branches run interleaved, its positions where
  every branch is and its transitions each branch's step or event from each
  (writ.spec.liveness-par), as a rank has them; there A and the view read the value of
  the branch that moved last, as the search's state is that branch's (`focused`).  An
  `any` is one transition per step it may start.  A nested spec is a transition to every
  value of the shape its interface gives each outcome, resting on its check (:relies).

  In a spec with vars the state carries them, as an invariant's induction carries them
  (#102, #104): each law ranges over the vars' shapes too and sets them before the
  transition runs (writ.spec.vars/with-vars), reads them after it, and T says the vars
  are of their shapes as well, which the keep laws carry; A and the view read the vars
  before and after the step (writ.spec.action), and the kernel's system's state is the
  position, the value and the vars (writ.lean.action).

  A spec that asks for a model check proves it by the reachable set R instead
  (writ.spec.action-model): R closed under every transition and each step from R
  meeting [A]_v, the same system with R for T."
  (:require [clojure.string :as str]
            [writ.evidence :as evidence]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-env :as benv]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.behaviour-induction :as induction]
            [writ.spec.behaviour-vars :as bvars]
            [writ.spec.interface :as iface]
            [writ.spec.liveness-par :as par]
            [writ.spec.model-search :as ms]))

(defn- outs-of [e] (vec (sort-by str (distinct (for [[_ edges] (:behaviour-graph e), [_ t] edges :when (keyword? t)] t)))))

(defn positions
  "The positions of e's states: every step but a join's, the first first, then the
  outcomes in :out."
  [e]
  (into (induction/positions e) (outs-of e)))

(defn carrier
  "The type the values at position pos range over, or nil."
  [{:keys [e] :as ctx} pos]
  (if (keyword? pos) (get (:out e) pos) (induction/carrier-of ctx pos)))

(defn transitions
  "ctx's spec's transitions, an event's constant sets as the literals of their items."
  [ctx]
  (mapv #(benv/resolved-sets (:spec-ns ctx) %) (induction/transitions ctx)))

(defn system
  "The positions and transitions a proof over ctx's spec's steps follows: {:ps :ts :fs}.
  The steps an `all` starts run interleaved: the fork's positions and transitions
  (writ.spec.liveness-par) in place of its branches' steps, its fork and its join, fs its
  forks; an event at a branch's step is the fork's; an event's constant sets as the
  literals of their items, which the prover reads."
  [{:keys [e] :as ctx}]
  (let [fs (par/forks e)
        on-branch (par/branch-steps e)]
    {:fs fs
     :ps (into (vec (remove on-branch (positions e))) (mapcat par/positions-of fs))
     :ts (into (vec (keep #(cond (or (= :join (:kind %)) (and (= :fork (:kind %)) (= 'all (:fork %)))) nil
                                 (contains? on-branch (:from %))
                                 (when (= :agent (:kind %))
                                   (assoc % :unstated (str "agent `" (:agent %) "` may run its actions inside the fork's"
                                                           " branches, which its interleavings do not state yet")))
                                 :else %)
                          (transitions ctx)))
               (map #(cond-> % (:env %) (update :env (fn [ev] (benv/resolved-sets (:spec-ns ctx) ev))))
                    (par/transitions e)))}))

(defn- conj-form [ts]
  (let [ts (remove true? ts)]
    (cond (some false? ts) false
          :else (case (count ts) 0 true 1 (first ts) (cons 'and ts)))))

(defn vars-map
  "The form of e's vars as the law binds them, {:total v__total ..}, or nil without vars."
  [e]
  (when (seq (bvars/declared e))
    (into {} (for [[sym] (bvars/declared e)] [(keyword (str sym)) (symbol (str "v__" sym))]))))

(defn region
  "The region property p assumes, as fns of a position, a value's form and the form of
  the vars' map (nil without vars): T, the value has the position's type and the vars
  their shapes, and J, they meet the invariants :invariant names there."
  [{:keys [e spec-ns] :as ctx} p]
  (let [invs (keep (fn [n] (some #(when (= n (:name %)) %) (induction/invariants e))) (:invariants p))]
    {:T (fn [pos x vm] (let [t (carrier ctx pos)]
                         (conj-form (concat (when-not (iface/any?* t) [(iface/shape-test spec-ns t x)])
                                            (when vm (for [[sym t] (bvars/declared e)]
                                                       (iface/shape-test spec-ns t (list (keyword (str sym)) vm))))))))
     ;; at a fork's position, of each branch at a step, with the vars every branch shares
     :J (fn [pos x vm]
          (conj-form (if (par/par? pos)
                       (for [[i s] (map-indexed vector (:cs pos)) :when (symbol? s)
                             inv invs, pr (induction/preds-at inv s)]
                         (bh/apply-pred pr [(list 'clojure.core/nth x i) vm] 1))
                       (for [inv invs, pr (induction/preds-at inv pos)] (bh/apply-pred pr [x vm] 1)))))}))

(defn same-form
  "The test that the step from value `in` at position from to value x' at to leaves the
  view :keep v the same (writ.spec/same) (with no view, the whole state: position, value and, with
  vars, pre and post the forms of their maps before and after it, the vars)."
  ([keep from to x'] (same-form keep from to x' nil nil))
  ([keep from to x' pre post]
   ;; compared with writ.spec/same: a view that holds a NaN as it was is kept (writ-c7d.120)
   (cond (nil? keep) (cond (not= from to) false
                           pre (list 'and (list 'writ.spec/same 'in x') (list 'writ.spec/same pre post))
                           :else (list 'writ.spec/same 'in x'))
         (vector? keep) (conj-form (for [k keep] (list 'writ.spec/same (list 'get 'in k) (list 'get x' k))))
         :else (list 'writ.spec/same (bh/apply-pred keep ['in pre] 1) (bh/apply-pred keep [x' post] 1)))))

(defn focused
  "Form f of a step from `in` at position from to x' at to, where from or to is a fork's
  position (writ.spec.liveness-par): `in` read as the value of the branch that moved last
  there, and t__act bound to the one at to, as the search's state is that branch's
  (writ.spec.model-search); f a fn of the form of the value after."
  [from to x' f]
  (let [at (fn [pos x] (if (par/par? pos) (list 'clojure.core/nth x (:at pos)) x))]
    (list 'let ['t__act (at to x') 'in (at from 'in)] (f 't__act))))

(defn ok-form
  "The test that the step from value `in` at position from to value x' at to meets
  [A]_v of action property f: the view the same, or A.  With vars, pre and post are
  the forms of their maps before and after the step.  At a fork's position A and a view
  read the value of the branch that moved last (focused); the whole state's view is the
  position and every branch's value."
  ([f from to x'] (ok-form f from to x' nil nil))
  ([{:keys [act keep] :as f} from to x' pre post]
   (if (or (par/par? from) (par/par? to))
     (let [a #(list 'boolean (bh/apply-pred act ['in % pre post] 2))]
       (if (nil? keep)
         (let [same (same-form nil from to x' pre post)
               fa (focused from to x' a)]
           (if (false? same) fa (list 'or same fa)))
         (focused from to x' #(let [same (same-form keep from to % pre post)]
                                (if (false? same) (a %) (list 'or same (a %)))))))
     (let [same (same-form keep from to x' pre post)
           a (list 'boolean (bh/apply-pred act ['in x' pre post] 2))]
       (if (false? same) a (list 'or same a))))))

(defn run-form
  "Every way transition tr goes from `in` reaches a state arrival holds of.  opts :state,
  for an event's, sets the vars around each value of its parameters.  A nested spec's
  goes to every value of the shape its interface gives the outcome (a finite type),
  each bound in turn."
  ([ctx tr arrival] (run-form ctx tr arrival nil))
  ([{:keys [e] :as ctx} tr arrival opts]
   (case (:kind tr)
     :env (benv/transition-form tr 'in arrival (select-keys opts [:state]))
     (:par-enter :par-move :par-env) (par/run-form ctx tr arrival :all opts)
     :nested (conj-form (for [y (ms/nested-values (:from tr) (:o tr))]
                          (list 'let ['out__nested (list 'quote y)
                                      'in__1 (bgraph/passing e (:from tr) (:o tr) 'out__nested)]
                                (arrival 'in__1))))
     (bh/run-hops [(bh/outcome-hop ctx (:from tr) (:o tr))] 'in arrival :all 1))))

(defn unstated
  "Why the induction for an action property of ctx's spec cannot be stated over
  positions ps and transitions ts."
  [{:keys [e] :as ctx} ps ts]
  (vec (distinct
         (concat
           (keep :unstated ts)
           (for [tr ts :when (= :nested (:kind tr))
                 why [(when (nil? (ms/nested-values (:from tr) (:o tr)))
                        (str "`" (:from tr) "` is a nested spec whose :out gives " (:o tr) " a shape that is no finite type"))
                      (when (seq (bvars/declared e)) (bvars/nested-frame e (:from tr)))]
                 :when why]
             why)
           (for [tr ts :when (= :env (:kind tr)) :let [why (benv/transition-unstated e tr)] :when why] why)
           (for [tr ts :when (= :par-env (:kind tr)) :let [why (benv/transition-unstated e (:env tr))] :when why] why)
           (for [tr ts :when (= :agent (:kind tr))]
             (str "agent `" (:agent tr) "` runs its actions between the steps, which an action property's"
                  " induction does not state yet"))
           (for [pos ps :when (nil? (carrier ctx pos))]
             (cond (keyword? pos) (str "the outcome " pos " has no type in :out to range over")
                   (par/par? pos) (str "a step of " (:id pos) " has no type its values range over"
                                       " (give it an ann of one parameter)")
                   :else (str "step `" pos "` has no type its values range over (give it an ann of one parameter)")))))))

(defn- law
  "The law of p's obligation id, over the values at position pos and, with vars, every
  value of the vars' shapes."
  [{:keys [e gname] :as ctx} p id pos body spec-only? & [tr]]
  (cond-> {:name (symbol (str gname "#temporal:" (:name p) ":" id))
           :kind (if spec-only? :spec-fact :temporal)
           :oid (str "behaviour." gname ".temporal." (:name p) "." (str/replace id ":" "."))
           :prop (bgraph/with-mapped-calls e (list 'forall (into ['in (carrier ctx pos)] (bvars/binders e)) body))
           :explain (str "an obligation of `" (:name p) "`'s induction, " id)
           ;; a transition that cannot fire from the region is one it need not follow
           :vacuous-ok true}
    spec-only? (assoc :guard-law true :step-of gname :spec-fact true)
    ;; a nested spec's transition rests on its interface, which its own check checks
    (= :nested (:kind tr)) (assoc :relies #{(:from tr)})))

(defn- under [h body] (if (true? h) body (list '=> h body)))

(defn- with-vars
  "The run of transition tr from `in` reaching a state arrival holds of, arrival a fn of
  the value's form and the form of the vars' map after the run: with vars, set first to
  the law's binders and read after it as vars__post."
  [{:keys [e] :as ctx} tr arrival]
  (if (seq (bvars/declared e))
    (let [state #(list 'writ.spec.vars/with-vars (vec (interleave (bvars/qualified e) (take-nth 2 (bvars/binders e)))) %)
          arr (fn [x'] (list 'let ['vars__post (bvars/vars-now e)] (arrival x' 'vars__post)))]
      ;; an event's vars are set again for each value of its parameters, inside the
      ;; per-value body, so one value's effect is not the next one's start
      (if (contains? #{:env :par-env} (:kind tr))
        (run-form ctx tr arr {:state state})
        (state (run-form ctx tr arr))))
    (run-form ctx tr #(arrival % nil))))

(defn- keep-law [{:keys [e] :as ctx} p {:keys [T J]} tr]
  (let [{:keys [from to]} tr
        pre (vars-map e)]
    (if (true? (T to 'x (when pre 'vars__post)))
      (law ctx p (str "keep:" (:id tr)) from true true)
      (law ctx p (str "keep:" (:id tr)) from (under (J from 'in pre) (with-vars ctx tr #(T to %1 %2)))
           ;; an event with no code keeps the value, and a nested spec's interface gives
           ;; it: a fact of the types alone
           (or (and (= :env (:kind tr)) (nil? (:by tr))) (= :nested (:kind tr)))
           tr))))

(defn- act-law [{:keys [e] :as ctx} p {:keys [T J]} tr]
  (let [{:keys [from to]} tr
        f (:formula p)
        pre (vars-map e)
        arrival (fn [x' post] (list 'or (list 'not (conj-form [(T to x' post) (J to x' post)])) (ok-form f from to x' pre post)))]
    (law ctx p (str "act:" (:id tr)) from (under (J from 'in pre) (with-vars ctx tr arrival))
         ;; an event with no code keeps the value, and a nested spec's interface gives
         ;; it: a fact of A and the types alone
         (or (and (= :env (:kind tr)) (nil? (:by tr))) (= :nested (:kind tr)))
         tr)))

(defn plan
  "The induction of action property p of ctx's spec: {:ps :ts :whole? :code? :laws
  [law] :unstated [why]}, or nil for a property that is no [][A]_v."
  [{:keys [e] :as ctx} p]
  (when (= :always-action (get-in p [:formula :kind]))
    (let [{:keys [ps ts]} (system ctx)
          why (unstated ctx ps ts)
          sh (region ctx p)]
      {:ps ps :ts (mapv #(select-keys % [:from :to]) ts)
       :whole? (nil? (get-in p [:formula :keep]))
       :code? (boolean (some #(not= :env (:kind %)) ts))
       :laws (if (seq why) [] (vec (concat (map #(keep-law ctx p sh %) ts) (map #(act-law ctx p sh %) ts))))
       :unstated why})))

;; --- what the check makes of it ----------------------------------------------------------------

(defn- proved?
  "Is law result r proved: by writ, or by the kernel though writ only tested it?"
  [r]
  (or (contains? #{:proved :evaluated} (:status r)) (evidence/kernel-checked? r)))

(defn law-reasons
  "Why law results rs (nil for one that did not run) do not prove the property."
  [rs]
  (let [failed (filter #(and (= :failed (:status %)) (not (:no-hypothesis %))) rs)
        undecided (remove #(or (nil? %) (contains? #{:proved :evaluated :tested} (:status %)) (some #{%} failed)) rs)
        missing (count (filter nil? rs))]
    (concat
      (for [r failed] (str "the obligation " (:law r) " fails"))
      (for [r undecided] (str (:law r) " is not decided"))
      (when (pos? missing) [(str missing " of the obligations did not run")])
      (when (and (seq rs) (empty? failed) (empty? undecided) (zero? missing) (not-every? proved? rs))
        [(str "the obligations are tested, not proved: " (str/join ", " (map :law (remove proved? rs))))]))))

(defn kernel-system
  "The kernel's check of the composition, under kernel options kopts
  (writ.spec.behaviour-induction/system-check): {:status :kernel-checked :theorem ..} or
  {:status :not-checked :reason ..}."
  [e p {:keys [ps ts whole?]} kopts]
  (induction/system-check
   kopts #((requiring-resolve 'writ.lean.action/spec-system!) (str (:target e) "." (:name p)) ps ts whole?)))

(defn region-reasons
  "Why the invariants p's region assumes do not hold of every reachable state for
  certain."
  [{:keys [invariant-verdicts]} p]
  (for [i (:invariants p)
        :let [v (get invariant-verdicts i)]
        :when (not= :proved v)]
    (str "the region's invariant `" i "` is " (if v (name v) "not checked") ", not proved")))

(defn broken?
  "Did the search's law result fail on a value, a run that breaks the property?  A law
  that threw (a type writ cannot generate values of, say) failed with no counterexample,
  which is no verdict."
  [r]
  (and (= :failed (:status r)) (seq (:counterexample r)) (not (:error r))))

(defn verdict
  "The verdict from the search's law result and the kernel's check, given the reasons
  the proof does not stand."
  [search kernel reasons]
  (cond (broken? search) :violated
        (and (empty? reasons) (= :kernel-checked (:status kernel))) :proved
        (contains? #{:tested :proved} (:status search)) :tested
        :else :unproved))

(defn summary
  "What action property p of ctx's spec came to, given the check's results by law
  name, the routing basis and, from writ.spec.liveness, the search's law name."
  [{:keys [e] :as ctx} p by-name basis search-law]
  (let [search (get by-name search-law)
        pl (plan ctx p)
        rs (map #(get by-name (:name %)) (:laws pl))
        basis (update (if (:code? pl) basis (assoc basis :laws [] :capped []))
                      :unproved into (region-reasons ctx p))
        pre (vec (concat (:unstated pl) (law-reasons rs) (:unproved basis) (:capped basis)))
        kernel (when (empty? pre) (kernel-system e p pl (:kernel-opts ctx)))
        reasons (cond-> pre
                  (and kernel (not= :kernel-checked (:status kernel)))
                  (conj (str "the kernel did not check the composition: " (induction/kernel-reason kernel))))
        v (verdict search kernel reasons)]
    (cond-> {:property (:name p) :formula (:form p) :verdict v :route :induction
             :search search-law
             :obligations (vec (for [[l r] (map vector (:laws pl) rs)]
                                 (cond-> {:law (:name l) :status (:status r)}
                                   (:kernel r) (assoc :kernel (get-in r [:kernel :status])))))
             :reasons (if (= :proved v) [] reasons)
             :routing (select-keys basis [:laws :capped :about])}
      kernel (assoc :kernel kernel))))

(defn verdict-text [{:keys [property formula verdict obligations reasons kernel routing route]}]
  (str "  temporal `" property "` " (pr-str formula) ": "
       (case verdict
         :proved (str "proved by " (if (= :model-check route) "the reachable set's certificate, " "induction over the transitions, ")
                      (count obligations) " obligations proved"
                      (when (and (seq obligations) (every? #(= :kernel-checked (:kernel %)) obligations))
                        " and kernel-checked")
                      " and the composition kernel-checked (" (:theorem kernel) ")"
                      (when (:about routing) (str "\n    proved " (:about routing))))
         :tested "no step the search reached from each input breaks it: tested, not proved"
         :violated "broken by a step (the law's run)"
         :unproved "unproved")
       (when (and (seq reasons) (not= :violated verdict))
         (str "\n    " (if (= :tested verdict) "not proved: " "") (str/join "; " reasons)))))

(defn spec-laws
  "The laws of the action properties of ctx's spec e."
  [ctx e]
  (mapcat #(:laws (plan ctx %)) (:behaviour-temporals e)))

(defn results-of
  "The summary of action property p, its :text among its keys."
  [ctx p by-name basis search-law]
  (let [s (summary ctx p by-name basis search-law)]
    (assoc s :text (verdict-text s))))
