(ns writ.lean.clj-model.total
  "A conformance goal proved by following the model's term, deciding each condition where it
   can and splitting only where it cannot (writ-c7d.131).

   The default script (writ.lean.clj-model.proof) simps the whole model, then splits every
   `if` of the whole goal and runs simp_all on each branch: each split copies the goal with
   every other branch in it, and an every? over a list whose element function simp cannot
   settle under its binder leaves `if List.all xs (isSome ∘ f) then … else CljM.allLx …`
   (writ.lean.clj-model.lists, `CljM.allL_split`), whose else branch is argued element by
   element (clj_model_pointwise) only to be refuted. Over ewd840-n's next-state checks that
   ran out of the 10M heartbeat budget.

   `clj_model_total` instead walks the goal's term from the top, keeping each subgoal to the
   part still to be argued:
   - a goal is `P t = true` for P one of `Option.isSome`, the truthiness of an optional answer
     (`truthy (getD t vnil)`, what every? reads of an element's answer), `CljM.truthy`, or a
     Bool itself;
   - `Option.bind (some v) f` is `f v` (definitionally), a bind of a bind is reassociated, and
     a bind of an `if` is pushed into its branches (`CljM.ans_bind_cond`, `ans_bind_ite`);
   - an `if` (`Bool.rec` on a Bool, `ite` on a Prop) is decided when its condition can be
     shown either way without a split (`ans_cond_true`, `ans_ite_pos`, …); else it is split
     (`ans_cond`, `ans_ite`) and each branch carries its condition as a hypothesis;
   - `List.all l p = true` (every?) is argued element by element through l's shape: a range
     from 0 by 1 at each index below its length (`CljM.all_range0_of`), a map, set, append or
     cons into its parts, anything else at every value of its type (`CljM.all_of_forall`);
   - an op applied to values is computed by simp with `clj_model` on that subterm alone, and
     the goal rewritten by the equation (`CljM.ans_congr`); an op simp has no lemma for (its
     constructor lemmas split on an argument that is not a constructor yet, as `nth` of a
     list parameter's vector) is unfolded and its match on the constructor argument reduced,
     which changes the goal only up to definitional equality;
   - a branch that cannot answer (`none`) is refuted by omega from the conditions on its path.
   A goal of none of these shapes, or a condition nothing above decides, fails the tactic, and
   the caller falls back to the script.

   Every lemma is a kernel theorem proved here (writ.lean.core/theorem: no axiom, no sorry, no
   native_decide); the tactic only chooses which to apply, and the kernel checks the proof term
   it builds against the conformance statement like any other."
  (:require [writ.lean.clj-model :as m]
            [writ.lean.config :as config]
            [writ.lean.clj-model.finite :as fin]
            [writ.lean.clj-model.total-lemmas :as tl]
            [writ.lean.clj-model.total-terms :refer [const one bool-ty btrue bfalse V vnil head-name args eqb refl option beta int-lit nat nat-lit nat-val fuel-bound sizes-in fuel-stepped? own-fuel? proj-reduce eqF-steps toNat-ofNat uncomp heads-of head-clash? mentions-term? every-value? every-answers? list-all? list-any? no-answer? no-fact-goal? nat-lt nat-le nat-add len]]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.reduce :as r]
            [writ.lean.state :as state]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.omega.frontend :as omega-frontend]
            [writ.lean.tactic.proof :as tp]
            [writ.lean.tc :as tc]
            [writ.kernel.budget :as kb]))

;; ── The lemmas ──────────────────────────────────────────────────────────────────────────

(def lemma-forms
  "The lemmas `clj_model_total` applies, in dependency order (writ.lean.clj-model.total-lemmas)."
  tl/lemma-forms)

(defn- present? [n] (some? (env/lookup @state/lean-env (name/from-string (str n)))))

(defn- ready?
  "Are the model constants lemma `form` speaks of defined (writ.lean.clj-model.lists's, which
   come with the list codecs)? Its own name and the lemmas before it aside."
  [form]
  (let [own (set (map second lemma-forms))]
    (every? #(or (own %) (present? %))
            (filter #(and (symbol? %) (.startsWith (str %) "CljM.")) (flatten (seq form))))))

(defn install!
  "Prove the lemmas not yet in the env whose constants are defined. Idempotent; a lemma waiting
   for writ.lean.clj-model.lists's is proved on a later call."
  []
  (locking #'install!
    (doseq [form lemma-forms
            :when (and (not (present? (second form))) (ready? form))]
      (m/eval-forms! [form])))
  :installed)

;; ── Failure ─────────────────────────────────────────────────────────────────────────────

(declare ^:dynamic *trace*)

(defn- fail! [msg & [data]]
  (when *trace* (swap! *trace* conj [:fail msg]))
  (throw (ex-info (str "Tactic error: clj_model_total: " msg) (merge {:kind :tactic-error ::failed true} data))))

;; ── Goals ───────────────────────────────────────────────────────────────────────────────

(def ^:dynamic ^:private *no-split*
  "In an attempt to decide a condition: no case split, only what follows from what is known."
  false)

;; writ-c7d.156: rank:initiate-probe spent about 9M heartbeats in these refutations failing
(def ^:dynamic ^:private *any-literal*
  "Following a term over an element of a choice of literals as any element, before its cases:
   no refutation from the every? facts (`refute-by-pair`, `refute-at-index`). Where the
   element's value matters they fail, at a few hundred thousand heartbeats each, and the cases
   tried next refute each literal's branch anyway."
  false)

(def ^:dynamic ^:private *fuel*
  "An atom of the steps left to the tactic's whole run."
  nil)

(def max-steps
  "The steps one `clj_model_total` may take before it gives up: each is a lemma applied, a
   subterm simplified or a condition decided."
  20000)

(defn- step! []
  (when *fuel*
    (when (neg? (swap! *fuel* dec)) (fail! "out of steps" {::out-of-steps true}))))

(defn- goal [ps gid] (tp/current-goal (assoc ps :goals [gid])))

(defn- new-goal
  "[ps id]: a new goal of type ty in gid's context."
  [ps gid ty]
  (tp/fresh-mvar ps ty (:lctx (goal ps gid))))

(defn- close [ps gid term]
  (tp/assign-mvar ps gid {:kind :exact :term term}))

(defn- spent
  "(f), and with a trace on, the heartbeats it spent as [:spent k n] (whether it returns or
   throws)."
  [k f]
  (if-let [tr *trace*]
    (let [hb kb/*heartbeats*
          h0 (if hb @hb 0)]
      (try (f) (finally (swap! tr conj [:spent k (- h0 (if hb @hb 0))]))))
    (f)))

(def ^:dynamic ^:private *failed*
  "An atom of the set of [tac goal] a tactic failed on in this run of `clj_model_total`, goal
   the type and local context it saw, or nil. A tactic's outcome is a function of those (and
   the environment, fixed within the run), so it is not run again on the same goal: it fails
   again. The walk meets the same goal often, each branch of a split above it trying the same
   decision, and a condition tried both ways trying the same arithmetic (writ-c7d.156). A goal
   with a metavariable not yet assigned is left out: a later one of the same id may be another."
  nil)

(defn- context-key
  "[type lctx] of gid, or nil when a metavariable not yet assigned is in either."
  [ps gid]
  (let [{:keys [type lctx]} (goal ps gid)]
    (when-not (or (e/has-mvar? type)
                  (some (fn [[_ d]] (or (e/has-mvar? (:type d)) (some-> (:value d) e/has-mvar?))) lctx))
      [type lctx])))

(defn- failed-key [ps gid tac]
  (when *failed*
    (when-let [[type lctx] (context-key ps gid)]
      [tac type lctx])))

(defn- hyps-key
  "For omega on gid with a goal it reads no fact from (`no-fact-goal?`): the key of omega on
   False in its context, whose failure is that of the search omega runs; nil otherwise."
  [ps gid tac]
  (when (and *failed* (= '(omega) tac))
    (when-let [[type lctx] (context-key ps gid)]
      (when (no-fact-goal? (:env ps) type)
        [tac (const "False") lctx]))))

(declare hyp-of)

(defn- fast-omega
  "ps with gid closed by omega's fast paths alone, `decide` and a hypothesis that is the goal
   (writ.lean.tactic.omega's try-decide and try-assumption), or nil."
  [ps gid]
  (or (when-let [ps' (omega-frontend/try-decide (assoc ps :goals [gid]))] [ps' (vec (:goals ps'))])
      (when-let [h (hyp-of ps gid (:type (goal ps gid)))] [(close ps gid (e/fvar h)) []])))

(defn- remember-failure!
  "Keep keys ks of a tactic that failed with ex, unless a budget or time limit ran out."
  [ex & ks]
  (when (not-any? config/budget-error? (take-while some? (iterate ex-cause ex)))
    (doseq [k ks :when k] (swap! *failed* conj k))))

(defn- run-fresh
  "[ps goals-left] after tactic tac on gid, run; its failure kept under k and k0."
  [ps gid tac shut? k k0]
  (try
    (let [ps' (a/run-tactic (assoc ps :goals [gid]) tac)
          gs (vec (:goals ps'))]
      (when (and shut? (seq gs)) (fail! "a tactic that leaves the goal open"))
      [ps' gs])
    (catch clojure.lang.ExceptionInfo ex
      (remember-failure! ex k k0)
      (throw ex))))

(defn- run
  "ps after tactic tac on goal gid alone: [ps goals-left]. With shut?, a tactic error unless
   it closes the goal (and that failure, too, is not tried again)."
  [ps gid tac & [shut?]]
  (spent (first tac)
         #(let [k (failed-key ps gid (if shut? [:shut tac] tac))
                k0 (hyps-key ps gid tac)
                failed! (fn [] (when k (swap! *failed* conj k)) (fail! "a tactic that failed on this goal before"))]
            (cond (and k (contains? @*failed* k)) (failed!)
                  ;; the search on these hypotheses failed before: only the fast paths are left
                  (and k0 (contains? @*failed* k0)) (or (fast-omega ps gid) (failed!))
                  :else (run-fresh ps gid tac shut? k k0)))))

(defn- attempt
  "(f) or nil when it fails as a tactic does. A budget or time limit running out is not a
   failure to try something else after: it is thrown on."
  [f]
  (try (f)
       (catch clojure.lang.ExceptionInfo ex
         (when (some config/budget-error? (take-while some? (iterate ex-cause ex)))
           (throw ex))
         nil)))

(defn- view
  "The goal `P t = true` as {:kind :P :ty :t :mk}: :mk builds the goal of another t. Kinds:
   :some (`Option.isSome t`), :answer (`truthy (getD t vnil)`: an element's answer read by
   every?), :val (`truthy t`), :bool (t itself)."
  [ty]
  (when (= "Eq" (head-name ty))
    (let [[_ l r] (args ty)]
      (when (= "Bool.true" (head-name r))
        (let [l (beta l)]
          (case (head-name l)
            "Option.isSome"
            (let [[β x] (args l) f (e/get-app-fn l)]
              {:kind :some :ty (option β) :β β :t x :P (e/app f β)
               :mk (fn [x'] (eqb (e/app* f β x') btrue))})
            "CljM.truthy"
            (let [[x] (args l)
                  [_ o d] (when (= "Option.getD" (head-name x)) (args x))]
              (if (and o (= "CljM.V.vnil" (head-name d)))
                (let [getd (e/get-app-fn x)
                      mk (fn [o'] (e/app (const "CljM.truthy") (e/app* getd V o' vnil)))]
                  {:kind :answer :ty (option V) :β V :t o
                   :P (e/lam "o" (option V) (mk (e/bvar 0)) :default)
                   :mk (fn [o'] (eqb (mk o') btrue))})
                {:kind :val :ty V :t x :P (const "CljM.truthy")
                 :mk (fn [x'] (eqb (e/app (const "CljM.truthy") x') btrue))}))
            {:kind :bool :ty bool-ty :t l :P (e/lam "b" bool-ty (e/bvar 0) :default)
             :mk (fn [x'] (eqb x' btrue))}))))))

(defn- hyp-of
  "The local of gid's context whose type is ty, or nil."
  [ps gid ty]
  (some (fn [[id d]] (when (and (= :local (:tag d)) (= ty (:type d))) id))
        (:lctx (goal ps gid))))

(declare prove prove-false simp-e range0? enum? prove-goal*)

(defn- prove-new
  "ps with a new goal of type ty, proved, and its id: [ps id]."
  [ps gid ty]
  (let [[ps id] (new-goal ps gid ty)]
    [(prove ps id) id]))

(defn- var-equation?
  "Might subst_vars substitute something in lctx: is there a hypothesis `a = b` with a or b a
   variable, or one whose type might reduce to an equation (its head no inductive type, and no
   connective or order known not to)? Without one subst_vars changes nothing, and omega after
   it reads the goal omega was just tried on (writ-c7d.156: rank and fair spent ~0.7M heartbeats
   in subst_vars that did nothing)."
  [env lctx]
  (some (fn [[_ d]]
          (let [ty (:type d)
                h (head-name ty)]
            (cond (= "Eq" h) (let [[_ l r] (args ty)] (or (e/fvar? l) (e/fvar? r)))
                  (or (e/forall? ty) (e/sort? ty)) false
                  (#{"Not" "LT.lt" "LE.le" "GT.gt" "GE.ge" "And" "Or" "Iff" "Ne" "True" "False"} h) false
                  (and h (= :induct (:kind (env/lookup env (name/from-string h))))) false
                  :else true)))
        lctx))

(defn- omega-substituted
  "gid closed by omega once its variable equations are substituted: a list parameter split to
   its empty case on the path (`xs = []`) and a count of it compared, which omega reads as
   `List.length []` only once xs is substituted (writ-c7d.90). nil when it leaves no one goal."
  [ps gid]
  (when (var-equation? (:env ps) (:lctx (goal ps gid)))
    (let [[ps' [g & more]] (run ps gid '(subst_vars))]
      (when (and g (empty? more)) (first (run ps' g '(omega)))))))

(defn- closed-idx
  "The distinct closed `CljM.idx α l k` in x, outside any binder."
  [x]
  (letfn [(go [x acc]
            (cond (and (= "CljM.idx" (head-name x)) (= 3 (count (args x))) (not (e/has-loose-bvars? x))) (conj acc x)
                  (e/app? x) (go (e/app-arg x) (go (e/app-fn x) acc))
                  :else acc))]
    (go x #{})))

(defn- index-fact
  "For h : `List.any l p = false` or `List.all l p = true` and an index k: [type proof] of
   `Option.all q (CljM.idx l k) = true`, what h says of the element at k (`CljM.any_false`,
   `CljM.all_idx`); nil for any other h."
  [st h ty k]
  (when (= "Eq" (head-name ty))
    (let [[_ l r] (args ty)
          mp (fn [eqn pf] (let [[_ a b] (args (tc/infer-type-only st eqn))]
                            (e/app* (const "Eq.mp" [lvl/zero]) a b eqn pf)))
          all-of (fn [α q xs pf] (e/app (mp (e/app* (const "CljM.all_idx") α q xs) pf) k))
          pf (case [(head-name l) (head-name r)]
               ["List.any" "Bool.false"] (let [[α xs p] (args l)
                                               e1 (e/app* (const "CljM.any_false") α p xs)
                                               ;; e1 : (List.any xs p = false) = (List.all xs q = true)
                                               all-q (second (args (nth (args (tc/infer-type-only st e1)) 2)))]
                                           (all-of α (last (args all-q)) xs (mp e1 (e/fvar h))))
               ["List.all" "Bool.true"] (let [[α xs p] (args l)] (all-of α p xs (e/fvar h)))
               nil)]
      (when pf [(tc/infer-type-only st pf) pf (second (args l))]))))

(defn- refute-by-index
  "Close gid from an every? or not-any? fact about a list (a hypothesis `List.all l p = true` or
   `List.any l p = false`) and an element of l the path reads by index (`CljM.idx l k` in a
   hypothesis): the fact stated at k, then each case of the element, closed by simp_all. A
   deactivate step under all-passive? reads an active node no node can be. nil when it does
   not close."
  [ps gid & [newest?]]
  (let [g (goal ps gid)
        lctx (:lctx g)
        st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
        locals (filter (fn [[_ d]] (= :local (:tag d))) lctx)
        ;; newest?: only the elements the newest hypothesis (a branch's condition) reads
        idxs (if newest?
               (some-> (last (sort-by key locals)) val :type closed-idx)
               (distinct (mapcat (fn [[_ d]] (closed-idx (:type d))) locals)))]
    (some (fn [o]
            (let [[_ l k] (args o)
                  facts (keep (fn [[id d]] (when-let [[ty pf xs] (index-fact st id (:type d) k)] (when (= xs l) [ty pf])))
                              locals)]
              (when (seq facts)
                (attempt
                 #(let [ps (reduce (fn [ps [ty pf]] (basic/exact (basic/have-tac ps "hidx" ty) pf))
                                   (assoc ps :goals [gid]) facts)
                        ;; only the facts and what the path says of the element: simp_all of the
                        ;; whole path's context, where this fails, spent the budget
                        lc (:lctx (tp/current-goal ps))
                        st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lc)
                        others (for [[id d] lc
                                     :when (and (= :local (:tag d))
                                                (not (contains? (closed-idx (:type d)) o))
                                                (attempt (fn [] (= (e/sort' lvl/zero) (tc/infer-type-only st (:type d))))))]
                                 id)
                        ps (reduce basic/clear ps (reverse others))
                        ps (basic/cases-eq ps o "hidx")
                        [ps gs] (spent 'refute-by-index
                                       (fn [] (let [ps' (a/run-tactic ps '(all_goals (simp_all [clj_model Function.comp])))]
                                                [ps' (:goals ps')])))]
                    (when (empty? gs) ps))))))
          idxs)))

(defn- range0-all
  "[n p b] for ty `List.all (CljM.rangeL 0 1 n) p = b` (b true or false), else nil."
  [ty]
  (when (= "Eq" (head-name ty))
    (let [[_ l r] (args ty)]
      (when (and (= "List.all" (head-name l)) (#{"Bool.true" "Bool.false"} (head-name r)))
        (let [[_ xs p] (args l)]
          (when (range0? xs) [(last (args xs)) p (= "Bool.true" (head-name r))]))))))

(defn- cond-atom
  "The first operand of a Bool `and` c that is not a literal (c itself when it is no `and`)."
  [c]
  (if (= "Bool.and" (head-name c))
    (let [[x y] (args c)] (if (#{"Bool.true" "Bool.false"} (head-name x)) (recur y) (recur x)))
    c))

(defn- open-conds
  "The conditions of the outermost `Bool.rec`s in x not yet decided (their major no
   constructor, outside any binder), each as `cond-atom` has it."
  [x]
  (letfn [(go [x acc]
            (cond (and (= "Bool.rec" (head-name x)) (= 4 (count (args x))))
                  (let [[_ a b c] (args x)]
                    (if (and (not (#{"Bool.true" "Bool.false"} (head-name c))) (not (e/has-loose-bvars? c)))
                      (conj acc (cond-atom c))
                      (go b (go a acc))))
                  (e/forall? x) (go (e/forall-body x) (go (e/forall-type x) acc))
                  (e/app? x) (go (e/app-arg x) (go (e/app-fn x) acc))
                  :else acc))]
    (go x [])))

(def ^:private arith-lemmas
  "A decision on the path as the arithmetic fact omega reads, a count of a chain its list's."
  '[decide_eq_true_eq decide_eq_false_iff_not CljM.clen_lchain CljM.length_set CljM.length_map CljM.idx_eq_none
    CljM.Int_le CljM.Int_lt Int.ofNat_eq_natCast Int.toNat_natCast])

(defn- simp-at
  "The tactic `simp` (`simp only` when only?) with lemmas at the hypotheses names (all with :all)."
  [only? lemmas names]
  (apply list (concat (if only? '[simp only] '[simp]) [lemmas] ['at] (if (= :all names) '[*] (map symbol names)))))

(defn- arith-form
  "[ps g]: gid with the hypotheses names (all with :all) in the arithmetic form omega reads, g
   nil when that closed it. The rewritten hypotheses are kept, so omega reads them in every case
   split under this one too."
  [ps gid names]
  (let [[ps' gs] (or (attempt #(run ps gid (simp-at true arith-lemmas names))) [ps [gid]])]
    [ps' (first gs)]))

(defn- finish-cased
  "ps with gid closed from its decisions: omega, the names simplified, or two that contradict;
   nil when none does. omega closes most, contradiction fewest (each failure costs about the same)."
  [ps gid names]
  (some (fn [tac] (attempt #(first (run ps gid tac true))))
        ['(omega) (simp-at false '[clj_model] names) '(contradiction)]))

(defn- close-cased
  "ps with gid closed once its decisions, the hypotheses names, are facts (`arith-form`, then
   `finish-cased`); nil when not. Only the names are rewritten (the rest of the context was, once,
   before the first case), which keeps each case cheap."
  [ps gid names]
  (let [[ps g] (arith-form ps gid names)]
    (if g (finish-cased ps g names) ps)))

(defn- decided-idx?
  "Is o already decided by a hypothesis `o = _` (a case `case-out` took)?"
  [locals o]
  (some (fn [[_ d]] (let [ty (:type d)] (and (= "Eq" (head-name ty)) (= o (second (args ty)))))) locals))

(def ^:private max-case-depth
  "The decisions `case-out` may split one element's goal on before it gives up."
  12)

(declare case-out)

(defn- case-target
  "[t o]: what `case-out` splits on next, the condition of an `if` (o nil) or an element read by
   index (o that element); nil when nothing is left. An element no case has decided yet comes
   first: one already decided is split again only when nothing else is."
  [locals]
  (if-let [c (first (mapcat #(open-conds (:type (val %))) locals))]
    [c nil]
    (let [os (distinct (mapcat #(closed-idx (:type (val %))) locals))
          o (first (concat (remove #(decided-idx? locals %) os) (filter #(decided-idx? locals %) os)))]
      (when o [o o]))))

(defn- literal-cases
  "[ps goals]: g, after a case on o, split again on each literal o's element can be (the newest
   local of its type, when that type is a choice of literals); [ps [g]] otherwise."
  [ps g o]
  (let [α (when o (first (args o)))
        w (when (and o (enum? (:env ps) α))
            (last (sort (keep (fn [[id d]] (when (and (= :local (:tag d)) (= α (:type d))) id))
                              (:lctx (goal ps g))))))]
    (if w
      (let [ps (basic/cases (assoc ps :goals [g]) w)] [ps (:goals ps)])
      [ps [g]])))

(defn- close-case
  "ps with g, one case of `case-out`, closed: its new hypotheses names reduced, put in
   arithmetic form (kept, so the deeper cases read them so too), then closed from its decisions
   or split further; nil when it stays open."
  [ps g names depth]
  (let [[ps gs] (or (attempt (fn [] (run ps g (simp-at true '[Bool.true_and Bool.false_and] names)))) [ps [g]])]
    (if (empty? gs)
      ps
      (let [[ps g] (arith-form ps (first gs) names)]
        (if (nil? g)
          ps
          (or (finish-cased ps g names) (case-out ps g (inc depth))))))))

(defn- case-out
  "Close gid, a contradiction between what the hypotheses say of one element, by cases on the
   conditions of their `if`s, outermost first, then on the elements they read by index (each
   value of an element of a choice of literals), each case's hypotheses reduced and the case
   closed from its decisions (`close-case`); nil when a case is left open."
  [ps gid depth]
  (step!)
  (let [locals (filter (fn [[_ d]] (= :local (:tag d))) (:lctx (goal ps gid)))
        [t o] (case-target locals)]
    (cond
      (nil? t) (close-cased ps gid :all)
      (> depth max-case-depth) nil
      :else
      (let [dep (vec (sort (keep (fn [[id d]] (when (mentions-term? (:type d) t) id)) locals)))
            hb (str "hb" depth)
            names (mapv (fn [i] (str "hd" depth "_" i)) (range (count dep)))
            ps (basic/cases-eq (reduce basic/revert (assoc ps :goals [gid]) (reverse dep)) t hb)
            one (fn [ps g]
                  (attempt #(let [ps (basic/intros (assoc ps :goals [g]) names)
                                  [ps gs] (literal-cases ps (first (:goals ps)) o)]
                              (reduce (fn [ps g] (or (close-case ps g (conj names hb) depth) (reduced nil))) ps gs))))]
        (reduce (fn [ps g] (or (one ps g) (reduced nil))) ps (:goals ps))))))

(defn- prepare-cases
  "ps with its goal's context in the arithmetic form `close-cased` reads, once."
  [ps]
  (or (attempt (fn [] (first (run ps (first (:goals ps)) (simp-at true arith-lemmas :all))))) ps))

(defn- cases-of
  "ps with its goal closed by `case-out`, the context first put in arithmetic form; nil when not."
  [ps]
  (let [ps (prepare-cases ps)]
    (if (empty? (:goals ps)) ps (case-out ps (first (:goals ps)) 0))))

(defn- refute-by-pair
  "Close gid from every? false of (range n) and every? true of it, of another test (rank's
   all-white of the next state against white-above of this one): the index where the second
   holds and the first does not (`CljM.all_false_true_range0`), the two facts about every?
   cleared, then the cases of that element (`case-out`). nil when it does not close. newest?:
   only a pair the newest hypothesis (a branch's condition) is one of."
  [ps gid & [newest?]]
  (let [lctx (:lctx (goal ps gid))
        alls (keep (fn [[id d]] (when (= :local (:tag d)) (when-let [x (range0-all (:type d))] [id x]))) lctx)
        nid (when newest? (key (last (sort-by key (filter (fn [[_ d]] (= :local (:tag d))) lctx)))))]
    (some (fn [[[h1 [n p _]] [h2 [_ q _]]]]
            (attempt
             #(let [pf (e/app* (const "CljM.all_false_true_range0") p q n (e/fvar h1) (e/fvar h2))
                    st (tc/attach-lctx (tc/mk-tc-state (:env ps)) lctx)
                    ps (basic/exact (basic/have-tac (assoc ps :goals [gid]) "hw" (tc/infer-type-only st pf)) pf)
                    [ps [g]] (run ps (first (:goals ps)) '(obtain [k hk hq hp] := hw))
                    ps (reduce (fn [ps id] (if (get (:lctx (tp/current-goal ps)) id) (basic/clear ps id) ps))
                               (assoc ps :goals [g]) (map first (reverse alls)))
                    ;; the tests applied to the element, reduced
                    ps (or (attempt (fn [] (first (run ps (first (:goals ps)) '(simp [clj_model] at hq hp))))) ps)]
                (if (empty? (:goals ps))
                  ps
                  (spent 'refute-by-pair (fn [] (cases-of ps)))))))
          (for [[h1 [n _ b] :as f] alls, [h2 [n2 _ b2] :as t] alls
                :when (and (not b) b2 (= n n2) (or (not newest?) (= nid h1) (= nid h2)))]
            [f t]))))

(defn- refute-at-index
  "Close gid from every? true of (range n) stated at an index k the path names (0, or a Nat
   parameter), when k < n follows (`CljM.all_range0_at`): every? of the colours at the token's
   node, against the colour its head reads. The facts about every? cleared, then the cases of
   that element (`case-out`). nil when it does not close."
  [ps gid]
  (let [lctx (:lctx (goal ps gid))
        alls (keep (fn [[id d]] (when (= :local (:tag d)) (when-let [[n q b] (range0-all (:type d))] (when b [id n q]))))
                   lctx)
        nat (const "Nat")
        ks (cons (e/app* (const "OfNat.ofNat" [lvl/zero]) nat (e/lit-nat 0) (e/app (const "instOfNatNat") (e/lit-nat 0)))
                 (keep (fn [[id d]] (when (and (= :local (:tag d)) (= nat (:type d))) (e/fvar id))) lctx))]
    (some (fn [[[h n q] k]]
            (attempt
             #(let [[ps lt] (new-goal ps gid (nat-lt k n))
                    [ps' gs] (run ps lt '(omega))
                    _ (when (seq gs) (fail! "no index"))
                    pf (e/app* (const "CljM.all_range0_at") q n k (e/mvar lt) (e/fvar h))
                    st (tc/attach-lctx (tc/mk-tc-state (:env ps')) lctx)
                    ps (basic/exact (basic/have-tac (assoc ps' :goals [gid]) "hq" (tc/infer-type-only st pf)) pf)
                    ps (reduce (fn [ps id] (if (get (:lctx (tp/current-goal ps)) id) (basic/clear ps id) ps))
                               ps (map first (reverse alls)))
                    ps (or (attempt (fn [] (first (run ps (first (:goals ps)) '(simp [clj_model CljM.head_idx] at *))))) ps)]
                (if (empty? (:goals ps))
                  ps
                  (spent 'refute-at-index (fn [] (cases-of ps)))))))
          (for [a alls, k ks] [a k]))))

(defn- run-cleared
  "run of tac on gid with the hypotheses whose type satisfies drop? cleared first."
  [ps gid drop? tac & [shut?]]
  (let [ids (keep (fn [[id d]] (when (and (= :local (:tag d)) (drop? (:type d))) id)) (:lctx (goal ps gid)))
        ps (reduce basic/clear (assoc ps :goals [gid]) (reverse (sort ids)))]
    (run ps (first (:goals ps)) tac shut?)))

(defn- bool-pair
  "[x hf ht]: hypotheses `x = false` and `x = true` in gid's context, or nil."
  [ps gid]
  (let [bools (into {} (keep (fn [[id d]]
                               (when (and (= :local (:tag d)) (= "Eq" (head-name (:type d))))
                                 (let [[t l r] (args (:type d))]
                                   (when (= "Bool" (head-name t))
                                     (case (head-name r) "Bool.true" [[l true] id] "Bool.false" [[l false] id] nil))))))
                    (:lctx (goal ps gid)))]
    (some (fn [[[l v] id]] (when (and v (bools [l false])) [l (bools [l false]) id])) bools)))

(defn- refute-by-head
  "Close gid from what its path says of a list parameter's first element (a state's colour at
   node 0, writ-c7d.155): the list's cases, the empty one by the facts on its length, the
   other at each literal its head can be when it is a choice of literals, each by simp_all.
   nil when one stays open."
  [ps gid]
  (let [lctx (:lctx (goal ps gid))
        ;; only a list of a choice of literals: a branch on its head that is no literal of the
        ;; choice is what the walk cannot refute otherwise, and trying others costs every caller
        ls (->> lctx
                (mapcat (fn [[_ d]] (when (= :local (:tag d)) (heads-of (:type d)))))
                distinct sort
                (filter #(when-let [d (get lctx %)] (enum? (:env ps) (first (args (:type d))))))
                ;; each a cases and a simp_all a case: only where the facts on the head clash
                (filter #(head-clash? lctx %)))]
    (some (fn [l]
            (attempt
             #(let [α (first (args (:type (get lctx l))))
                    ps (basic/cases (assoc ps :goals [gid]) l)
                    shut (fn [ps g] (let [[ps gs] (run ps g '(simp_all [clj_model List.map_cons List.head?_cons CljM.idx Option.map_some
                                                                           Option.getD_some List.any List.all Function.comp]))]
                                      (if (empty? gs) ps (fail! "a case of a list it cannot refute"))))
                    [g-nil g-cons] (:goals ps)
                    ps (shut ps g-nil)
                    hd (when (enum? (:env ps) α)
                         (some (fn [[id d]] (when (and (= :local (:tag d)) (not (get lctx id)) (= α (:type d))) id))
                               (sort-by key (:lctx (goal ps g-cons)))))]
                (if hd
                  (let [ps (basic/cases (assoc ps :goals [g-cons]) hd)]
                    (reduce shut ps (:goals ps)))
                  (shut ps g-cons)))))
          ls)))

(defn- refute-by-facts
  "Close gid from facts its path states together (none while deciding a condition without a
   split: a refutation that fails there is the common case, and the split that follows carries
   the conditions anyway); nil when they do not refute it."
  [ps gid]
  (when-not *no-split*
    ;; conditions that contradict each other once one is put into another (a Bool parameter
    ;; decided, and a comparison of what it encodes): the goal's context holds the parameters
    ;; and the path's conditions only, so this simp_all is small. The every? facts over a
    ;; range are left out: simp_all cannot instantiate them, a pair of them that contradict is
    ;; `bool-pair`, and rewriting the rest with them, and them with the rest, cost
    ;; rank:initiate-probe 3.4M heartbeats for no closed goal
    ;; the head's cases first: they run only where the facts on a list's head clash, and there
    ;; they close what simp_all did not (fair:initiate-probe: 78 branches, each after a
    ;; simp_all that failed, writ-c7d.156)
    (or (refute-by-head ps gid)
        (attempt #(first (run-cleared ps gid range0-all '(simp_all [clj_model]) true)))
        (refute-by-index ps gid)
        ;; not on an element of a choice of literals tried as any element: its cases follow if
        ;; that fails, and are refuted one by one
        (when-not *any-literal*
          (or (refute-by-pair ps gid) (refute-at-index ps gid))))))

(defn- refute
  "Close gid, whose branch cannot answer, from the conditions on its path."
  [ps gid]
  (step!)
  (if-let [[x hf ht] (bool-pair ps gid)]
    (close ps gid (e/app* (const "CljM.bool_absurd") (:type (goal ps gid)) x (e/fvar hf) (e/fvar ht)))
    (or (attempt #(first (run ps gid '(omega))))
        (attempt #(omega-substituted ps gid))
        (refute-by-facts ps gid)
        (do (when *trace* (swap! *trace* conj [ps gid]))
            (fail! "a branch that does not answer, and its conditions do not refute it")))))

(defn- with-hyp
  "ps with gid proved under hypothesis h (a new local `hc`, simplified, then the goal)."
  [ps gid]
  (let [[ps [g]] (run ps gid '(intro hc))
        r (attempt #(run ps g '(simp [clj_model CljM.truthy_and CljM.truthy_or] at hc)))
        ;; a branch whose condition reads an element no element can be (every? or not-any?
        ;; of its list is known), or is an every? its other every? facts rule out, closes at
        ;; once, before its term is followed
        early (fn [ps g] (or (refute-by-index ps g true) (refute-by-pair ps g true) (prove ps g)))]
    (cond (nil? r) (early ps g)
          (empty? (second r)) (first r)
          :else (early (first r) (first (second r))))))

(defn- split
  "gid by lemma `lem` applied to `pre` and one goal per [hyp goal-type] in `branches`, each
   proved under its hypothesis."
  [ps gid lem pre branches]
  (when *no-split* (fail! "a condition it cannot decide"))
  (step!)
  (let [[ps ids] (reduce (fn [[ps ids] [h ty]]
                           (let [[ps id] (new-goal ps gid (e/forall' "hc" h ty :default))] [ps (conj ids id)]))
                         [ps []] branches)
        ps (close ps gid (apply e/app* (const lem) (concat pre (map e/mvar ids))))]
    (reduce with-hyp ps ids)))

(defn- by
  "gid by lemma `lem` applied to `pre` and then a proof of each goal type in `tys` (a nil type
   takes the proof given by the next of `given`)."
  [ps gid lem pre tys]
  (step!)
  (let [[ps ids] (reduce (fn [[ps ids] ty] (let [[ps id] (new-goal ps gid ty)] [ps (conj ids id)])) [ps []] tys)
        ps (close ps gid (apply e/app* (const lem) (concat pre (map e/mvar ids))))]
    (reduce prove ps ids)))

(defn- reduce-to
  "gid closed by the goal of type ty, definitionally equal to it."
  [ps gid ty]
  (step!)
  (let [[ps id] (new-goal ps gid ty)]
    (prove (close ps gid (e/mvar id)) id)))

(defn- finite-decided
  "[:t ps proof] or [:f ps proof] of Bool c over a few Bool parameters (writ.lean.clj-model.
   finite) by evaluation from the facts on the path of the same kind; nil when c is no such
   term, there are no such facts (a condition true or false at every value is rare, and
   evaluating it cost ewd840-n's obligations more than it saved), or they decide it neither
   way (it is then tried as any other condition: splitting it whole instead cost ewd840-n's
   obligations up to a tenth more heartbeats)."
  [ps gid c]
  (let [lctx (:lctx (goal ps gid))]
    (when (and (fin/finite? (:env ps) lctx c) (fin/facts? (:env ps) lctx c))
      (step!)
      (or (some->> (fin/decide-proof (:env ps) lctx c btrue) (vector :t ps))
          (some->> (fin/decide-proof (:env ps) lctx c bfalse) (vector :f ps))))))

(defn- decided
  "[lemma proof] that Bool c is true (`:t`) or false (`:f`) without a split, or nil."
  [ps gid c]
  (cond
    (= "Bool.true" (head-name c)) [:t nil]
    (= "Bool.false" (head-name c)) [:f nil]
    :else
    (or (when-let [h (hyp-of ps gid (eqb c btrue))] [:t ps (e/fvar h)])
        (when-let [h (hyp-of ps gid (eqb c bfalse))] [:f ps (e/fvar h)])
        (finite-decided ps gid c)
        ;; already deciding a condition without a split: one inside it is not tried both ways
        ;; again (that nests, each level doubling the work, on a goal that fails anyway)
        (when-not *no-split*
          (binding [*no-split* true]
            (or (attempt #(let [[ps id] (prove-new ps gid (eqb c btrue))] [:t ps (e/mvar id)]))
                (attempt #(let [[ps id] (new-goal ps gid (e/app* (const "Eq" [one]) bool-ty c bfalse))]
                            [:f (prove-false ps id) (e/mvar id)]))))))))

(defn- prove-prop
  "Close gid, a Prop goal (an arithmetic fact), from the context."
  [ps gid]
  (step!)
  ;; a hypothesis that is the fact itself: matched as it is written. The `assumption` tactic
  ;; matches up to definitional equality, and on a fact about 2147483647 it can unfold the
  ;; numerals' arithmetic for millions of heartbeats
  (or (when-let [h (hyp-of ps gid (:type (goal ps gid)))] (close ps gid (e/fvar h)))
      (attempt #(first (run ps gid '(omega))))
      ;; simp of the fact alone (cached: it reads no hypothesis), then omega or a hypothesis
      (when-let [[p2 pf] (simp-e ps gid (:type (goal ps gid)))]
        (case (head-name p2)
          "True" (close ps gid (cond->> (const "True.intro")
                                 pf (e/app* (const "Eq.mpr" [lvl/zero]) (:type (goal ps gid)) p2 pf)))
          "False" nil
          (let [[ps id] (new-goal ps gid p2)
                ps (close ps gid (if pf
                                   (e/app* (const "Eq.mpr" [lvl/zero]) (:type (goal ps gid)) p2 pf (e/mvar id))
                                   (e/mvar id)))]
            (or (attempt #(first (run ps id '(omega))))
                (when-let [h (hyp-of ps id p2)] (close ps id (e/fvar h)))))))
      (fail! "an arithmetic fact it cannot show")))

(defn- prop-decided
  "[:t ps proof] or [:f ps proof] of Prop p (or its negation) without a split, or nil."
  [ps gid p]
  (or (attempt #(let [[ps id] (new-goal ps gid p)] [:t (prove-prop ps id) (e/mvar id)]))
      (attempt #(let [[ps id] (new-goal ps gid (e/app (const "Not") p))] [:f (prove-prop ps id) (e/mvar id)]))))

(def ^:dynamic ^:private *simp-cache*
  "x -> what simp made of it, in one run of the tactic: simp with `clj_model` alone reads no
   hypothesis, so the same x simplifies the same way on every path (it meets x again on each
   branch of a split above it, and when a condition is tried both ways)."
  nil)

(defn- simp-e [ps gid x & [lemmas]]
  (let [lemmas (or lemmas '[clj_model])
        c *simp-cache*
        hit (when c (find @c [lemmas x]))]
    (if hit
      (val hit)
      (let [r (spent 'simp-e #(a/simp-expr-in-goal (assoc ps :goals [gid]) lemmas x))]
        (when c (swap! c assoc [lemmas x] r))
        r))))

(defn- by-simp
  "gid with its term t simplified by simp (`CljM.ans_congr`), or nil when simp leaves t."
  [ps gid {:keys [ty P t mk]} & [lemmas]]
  (when-let [[t2 pf] (simp-e ps gid t lemmas)]
    (if pf
      (by ps gid "CljM.ans_congr" [ty P t t2 pf] [(mk t2)])
      (reduce-to ps gid (mk t2)))))

(def ^:private walkable
  "The heads `prove` reads, which unfolding an op must reach to be kept."
  #{"Bool.rec" "ite" "Option.some" "Option.none" "Option.bind" "Bool.true" "Bool.false"})

(def unfold-heartbeats
  "The heartbeats `unfold-op` may spend on one op. Unfolding an op on constructors takes a few
   hundred; one whose recursion runs on a fuel that is not a numeral (`CljM.eqF` of two states,
   its fuel their sizes) reduces the fuel's arithmetic instead, and ewd840-n's enabled:system
   spent its whole budget there (writ-c7d.90)."
  20000)

(defn- capped
  "(f) with at most n of the heartbeats left, or nil when it spends them; the heartbeats it
   spent are charged to the budget. The budget itself running out is thrown on."
  [n f]
  (let [outer kb/*heartbeats*
        left (if outer @outer Long/MAX_VALUE)
        cap (min n left)
        hb (volatile! (long cap))]
    (try (binding [kb/*heartbeats* hb] (f))
         (catch clojure.lang.ExceptionInfo ex
           (if (and (< cap left) (neg? @hb)
                    (some config/budget-error? (take-while some? (iterate ex-cause ex))))
             nil
             (throw ex)))
         (finally (when outer (vswap! outer - (- cap (max @hb -1))))))))

(defn- unfold-to-walkable
  "t unfolded at most n times until its head is one `prove` reads, or nil."
  [env lctx t n]
  (loop [x t n n]
    (when (pos? n)
      (when-let [x' (r/unfold-head-once env x lctx nil)]
        (if (walkable (head-name x')) x' (recur x' (dec n)))))))

(defn- unfold-op
  "t, an op of the model applied to its arguments, unfolded and its matches on constructors
   reduced (delta, beta, iota: definitionally equal to t) until its head is one `prove` reads;
   nil when that takes more than a few unfoldings or `unfold-heartbeats`, or the head is not a
   `CljM.` op."
  [ps gid t]
  (when (some-> (head-name t) (.startsWith "CljM."))
    (let [lctx (:lctx (goal ps gid))]
      (capped unfold-heartbeats #(unfold-to-walkable (:env ps) lctx t 4)))))

(defn- by-unfold
  "gid with t unfolded (`unfold-op`), or nil."
  [ps gid {:keys [mk]} t]
  (when-let [t2 (unfold-op ps gid t)]
    (reduce-to ps gid (mk t2))))

(declare replace-in)

(defn- find-cond
  "The first `if` on a Bool (`Bool.rec` with a constant motive) strictly inside t, outside any
   binder, or nil."
  [t]
  (letfn [(go [x top?]
            (cond (and (not top?) (= "Bool.rec" (head-name x)) (= 4 (count (args x)))
                       (not (e/has-loose-bvars? x))
                       (not (e/has-loose-bvars? (e/lam-body (first (args x))))))
                  x
                  (e/app? x) (or (go (e/app-fn x) true) (go (e/app-arg x) false))
                  :else nil))]
    (go t true)))

(defn- by-app-cond
  "gid with t, a term with an `if` on a Bool inside it (the first, or x), as the `if` of t with
   each branch in its place (`CljM.ans_app_cond`), or nil."
  [ps gid {:keys [ty P mk]} t & [x]]
  (when-let [x (or x (find-cond t))]
    (let [[motive a b c] (args x)
          α (e/lam-body motive)
          f (e/lam "z" α (replace-in t x (e/bvar 0)) :default)]
      (by ps gid "CljM.ans_app_cond" [α ty P f a b c]
          [(mk (e/app* (const "Bool.rec" [one]) (e/lam "_" bool-ty ty :default)
                       (replace-in t x a) (replace-in t x b) c))]))))

(declare enum?)

(defn- find-idx
  "The first `CljM.idx` application in t outside any binder, or nil."
  [t]
  (cond (= "CljM.idx" (head-name t)) (when-not (e/has-loose-bvars? t) t)
        (e/app? t) (or (find-idx (e/app-fn t)) (find-idx (e/app-arg t)))
        :else nil))

(defn- replace-in
  "t with o replaced by x, outside any binder."
  [t o x]
  (cond (= t o) x
        (e/app? t) (e/app (replace-in (e/app-fn t) o x) (replace-in (e/app-arg t) o x))
        :else t))

(defn- by-opt-split
  "gid with t, a term over a list element by index (`CljM.idx α l k`, an optional value), as
   each case of that value (`CljM.ans_opt`): one where it is none, under that hypothesis (from
   which simp reads the index past the end), and one for each element; or nil."
  [ps gid {:keys [ty P mk]} t]
  (when-let [o (find-idx t)]
    (when *no-split* (fail! "an element it cannot decide"))
    (let [[α] (args o)
          oty (option α)
          F (e/lam "z" oty (replace-in t o (e/bvar 0)) :default)
          none (e/app (const "Option.none" [lvl/zero]) α)
          some-x (e/app* (const "Option.some" [lvl/zero]) α (e/bvar 1))
          eqo (fn [rhs] (e/app* (const "Eq" [one]) oty o rhs))
          [ps g1] (new-goal ps gid (e/forall' "hc" (eqo none) (mk (replace-in t o none)) :default))
          [ps g2] (new-goal ps gid (e/forall' "x" α
                                              (e/forall' "hc" (eqo (e/app* (const "Option.some" [lvl/zero]) α (e/bvar 0)))
                                                         (mk (replace-in t o some-x)) :default)
                                              :default))
          ps (close ps gid (e/app* (const "CljM.ans_opt") α ty P F o (e/mvar g1) (e/mvar g2)))
          ps (with-hyp ps g1)
          [ps [g]] (run ps g2 '(intro x))
          lit? (enum? (:env ps) α)]
      ;; an element of a choice of literals is each literal, should the walk need which
      ;; (an element of any other type is followed once: tried again it fails again)
      (if lit?
        (or (binding [*any-literal* true] (attempt #(with-hyp ps g)))
            (let [[ps gs] (run ps g '(cases x))] (reduce with-hyp ps gs)))
        (with-hyp ps g)))))

(defn- proved-true
  "[:t ps proof] of `c = true` with splits, for a condition `every-answers?` (which must hold),
   `list-all?` (which is tried: what fails is decided or split as any other), or `list-any?`
   whose other branch a cannot answer (which is tried: the enabled obligations' some over a
   state's nodes, writ-c7d.155); else nil."
  [ps gid c & [a]]
  (let [must #(let [[ps id] (prove-new ps gid (eqb c btrue))] [:t ps (e/mvar id)])]
    (cond (every-answers? c) (if (every-value? c) (attempt must) (must))
          (list-all? c) (attempt must)
          (and a (not *no-split*) (list-any? c) (no-answer? a)) (attempt must))))

(def ^:private all-truthy-k
  ;; every?'s continuation of the unordered branch (colls: CljM.every), `fun rs => some (vbool (allTruthy rs))`
  (e/app* (const "Option.some" [lvl/zero]) V (e/app (const "CljM.V.vbool") (e/app (const "CljM.allTruthy") (e/bvar 0)))))

(defn- every-unordered
  "gid, `P (Bool.rec a b (ord v)) = true` of an every? over v (colls: CljM.every): a, the
   unordered branch, `bind (bind (mapC f it) k) g`, b `bind (everyC f it) g`. Where the map
   answers the two agree (`CljM.ans_cond_everyC`), so a alone is followed, not each branch
   with all that follows it (writ-c7d.172). v a hash set or map, and P must not hold of none;
   nil when they are not so, or a fails (an element's test that does not answer)."
  [ps gid {:keys [P mk]} a b c]
  (when (and (= "CljM.ord" (head-name c))
             ;; a hash set or hash map, whose order is unknown past one element: an ordered
             ;; collection's every? is followed in order, as its lemmas read it
             (#{"CljM.V.vset" "CljM.V.vumap"} (head-name (first (args c))))
             (= "Option.bind" (head-name a)) (= "Option.bind" (head-name b)))
    (let [[_ β m1 g] (args a)
          [_ β2 m2 g2] (args b)]
      (when (and (= β β2) (= g g2) (= "CljM.everyC" (head-name m2)) (= "Option.bind" (head-name m1)))
        (let [[f it] (args m2)
              [_ _ mm k] (args m1)]
          (when (and (= mm (e/app* (const "CljM.mapC") f it))
                     (e/lam? k) (= V (e/lam-type k)) (= all-truthy-k (e/lam-body k))
                     (= "Bool.false" (fin/closed-value (:env ps) (e/app P (e/app (const "Option.none" [lvl/zero]) β)))))
            (attempt #(by ps gid "CljM.ans_cond_everyC" [β P f it g c (refl bfalse)] [(mk a)]))))))))

(defn- prove-cond
  "gid, `P (Bool.rec a b c) = true`. An every?'s order (`every-unordered`) is not split on. A
   condition with an `if` of its own inside is split on that one first, so the hypothesis each
   branch carries is about a condition already decided (one the later steps of the path cannot
   reach into)."
  [ps gid {:keys [ty P mk] :as v} [_ a b c]]
  (or
   (every-unordered ps gid v a b c)
   (if-let [[side ps' h] (or (proved-true ps gid c a) (decided ps gid c))]
     (cond (nil? h) (reduce-to ps gid (mk (if (= :t side) b a)))
           (= :t side) (by ps' gid "CljM.ans_cond_true" [ty P a b c h] [(mk b)])
           :else (by ps' gid "CljM.ans_cond_false" [ty P a b c h] [(mk a)]))
     (let [t (e/app* (const "Bool.rec" [one]) (e/lam "_" bool-ty ty :default) a b c)]
       (or (when-not *no-split*
             (when-let [x (find-cond (e/app (const "Bool.not") c))]
               (by-app-cond ps gid v t x)))
           (split ps gid "CljM.ans_cond" [ty P a b c] [[(eqb c bfalse) (mk a)] [(eqb c btrue) (mk b)]]))))))

(defn- prove-ite
  "gid, `P (ite p a b) = true`."
  [ps gid {:keys [ty P mk]} [_ p inst a b]]
  (if-let [[side ps' h] (or (when (and (= "Eq" (head-name p)) (= "Bool.true" (head-name (last (args p)))))
                              (proved-true ps gid (second (args p))))
                            (prop-decided ps gid p))]
    (if (= :t side)
      (by ps' gid "CljM.ans_ite_pos" [ty P p inst a b h] [(mk a)])
      (by ps' gid "CljM.ans_ite_neg" [ty P p inst a b h] [(mk b)]))
    (split ps gid "CljM.ans_ite" [ty P p inst a b] [[p (mk a)] [(e/app (const "Not") p) (mk b)]])))

(defn- simp-bind
  "gid, `P (Option.bind m f) = true`, with m computed by simp (`CljM.ans_congr`) or unfolded."
  [ps gid {:keys [β P mk] :as v} t & [lemmas]]
  (let [[α _ m f] (args t)
        m (beta m)
        bind (e/get-app-fn t)
        mk-bind (fn [ty1 ty2 x g] (e/app* bind ty1 ty2 x g))]
    (if-let [[m2 pf] (if lemmas
                       (simp-e ps gid m lemmas)
                       (or (simp-e ps gid m) (some-> (unfold-op ps gid m) (vector nil))))]
      (if pf
        (by ps gid "CljM.ans_congr" [(:ty v) P t (mk-bind α β m2 f)
                                     (e/app* (const "congrArg" [one one]) (option α) (option β) m m2
                                             (e/lam "z" (option α) (mk-bind α β (e/bvar 0) f) :default) pf)]
            [(mk (mk-bind α β m2 f))])
        (reduce-to ps gid (mk (mk-bind α β m2 f))))
      (when-not lemmas
        ;; an op on an `if` (rank's `(* n (cond …))`): the `if` taken out, the op computed in
        ;; each branch
        (or (when-let [x (find-cond m)] (by-app-cond ps gid v t x))
            (fail! "a bind it cannot compute" {:m m}))))))

;; ── `=` at a fuel that is a state's size (writ-c7d.155) ────────────────────────────────────

(defn- fuel-fact
  "ps with gid, a fact of Nat order about a fuel, closed by omega from the sizes in `fuel` and in
   the equations of Nat in gid's context (a fuel stepped, `CljM.ans_fuel`): each is positive,
   and a chain's is above its list's length (`CljM.len_lt_size_lchain`); or nil."
  [ps gid fuel]
  (attempt
   #(let [sizes (into (sizes-in fuel)
                      (mapcat (fn [[_ d]] (let [ty (:type d)]
                                            (when (and (= :local (:tag d)) (= "Eq" (head-name ty)) (= nat (first (args ty))))
                                              (sizes-in ty)))))
                      (:lctx (goal ps gid)))
          facts (mapcat (fn [sz]
                          (let [v (first (args sz))]
                            (cons [(nat-lt (nat-lit 0) sz) (e/app (const "CljM.size_pos") v)]
                                  (when (= "CljM.lchain" (head-name v))
                                    (let [ys (first (args v))]
                                      [[(nat-lt (len ys) sz) (e/app (const "CljM.len_lt_size_lchain") ys)]])))))
                        (sort-by str sizes))
          ps (reduce (fn [ps [ty pf]] (basic/exact (basic/have-tac ps "hsz" ty) pf)) (assoc ps :goals [gid]) facts)
          g (first (:goals ps))
          ;; a chain's list is a map or a set of another's: the lengths as that one's
          [ps gs] (or (attempt (fn [] (run ps g '(simp only [CljM.length_set CljM.length_map] at *)))) [ps [g]])
          [ps gs] (if (seq gs) (run ps (first gs) '(omega)) [ps gs])]
      (when (empty? gs) ps))))

(defn- fuel-lengths
  "ps with goal gid, under `hn : n + k = fuel` (`CljM.ans_fuel`), with `List.length ys ≤ n` for
   each chain `CljM.lchain ys` whose size is in fuel (what `CljM.eqF_chain_some` asks of the
   fuel of a chain's `=`), and hn cleared: the sizes in it are a state's, which simp_all and
   subst_vars on a later path's facts would compute; nil when omega does not show one."
  [ps gid fuel]
  (let [n (some (fn [[id d]] (when (and (= :local (:tag d)) (= nat (:type d))) id))
                (reverse (sort-by key (:lctx (goal ps gid)))))
        hn (key (last (sort-by key (filter #(= :local (:tag (val %))) (:lctx (goal ps gid))))))
        yss (keep (fn [sz] (let [v (first (args sz))] (when (= "CljM.lchain" (head-name v)) (first (args v)))))
                  (sort-by str (sizes-in fuel)))]
    (some-> (reduce (fn [ps ys]
                      (let [ps (basic/have-tac ps "hlen" (nat-le (len ys) (e/fvar n)))
                            [tg mg] (:goals ps)]
                        (if-let [ps (fuel-fact ps tg fuel)]
                          (assoc ps :goals [mg])
                          (reduced nil))))
                    (assoc ps :goals [gid]) yss)
            (basic/clear hn))))

(defn- by-dite
  "gid with m, an `if` on a Prop whose branches take its proof (`dite`), as the branch its
   decided condition picks (`dif_pos`, `dif_neg`); wrap builds the goal's term from
   m's replacement. nil when the condition is not decided."
  [ps gid {:keys [ty P mk]} t m wrap]
  (let [[α p inst a b] (args m)]
    (when-let [[side ps h] (prop-decided ps gid p)]
      (let [m2 (beta (e/app (if (= :t side) a b) h))
            ;; dif_pos/dif_neg: {c} {h} hc {α : Sort u} {t} {e}
            pf (e/app* (const (if (= :t side) "dif_pos" "dif_neg") [one]) p inst h α a b)
            t2 (wrap m2)]
        (by ps gid "CljM.ans_congr"
            [ty P t t2 (e/app* (const "congrArg" [one one]) α ty m m2 (e/lam "z" α (wrap (e/bvar 0)) :default) pf)]
            [(mk t2)])))))

(defn- eqF-step
  "gid with its `CljM.eqF (x + k) mode a b`, k a numeral, stepped by the lemma of its shape
   (`eqF-steps`, each proved by rfl once for every n) to what it computes at x + (k - 1), or
   nil. Not simp: its unfolding of eqF to the definition's `dite` leaves the kernel comparing
   that with the eqF by evaluating both whole comparisons (writ-c7d.155)."
  [ps gid congr m]
  (let [[fuel mode a b] (args m)
        a (proj-reduce a) b (proj-reduce b)
        md (nat-val mode)
        ha (head-name a) hb (head-name b)
        [lem fields] (or (get eqF-steps [md ha nil]) (get eqF-steps [md nil hb])
                         (when (and (= 0 md) (= "CljM.V.vkw" ha)) ["CljM.eqF_kw" [:a0 :b :n]]))]
    (when lem
      (let [[x k] (take-last 2 (args fuel))
            n (nat-add x (nat-lit (dec (nat-val k))))
            field (fn [f] (case f :a a :b b :n n
                            (let [[w i] [(subs (name f) 0 1) (Long/parseLong (subs (name f) 1))]]
                              (nth (args (if (= "a" w) a b)) i))))
            pf (apply e/app* (const lem) (if (some #{:n} fields) (map field fields) (cons n (map field fields))))
            st (tc/attach-lctx (tc/mk-tc-state (:env ps)) (:lctx (goal ps gid)))
            m2 (last (args (tc/infer-type-only st pf)))]
        (congr ps m2 pf)))))

(defn- eqF-view
  "What by-eqF reads of gid's term t, `CljM.eqF fuel mode a b` or a bind of one: those, with a
   and b read through items/hd/ev as the constructors they are (`proj-reduce`); wrap, the
   goal's term with the eqF replaced; and congr, gid closed by the term with the eqF as m2
   given pf : eqF = m2 (`CljM.ans_congr`)."
  [gid {:keys [P mk] :as v} t]
  (let [bind? (= "Option.bind" (head-name t))
        [α _ m f] (if bind? (args t) [bool-ty nil t nil])
        m (beta m)
        [fuel mode a b] (args m)
        eqF? (= 4 (count (args m)))
        a (if eqF? (proj-reduce a) a) b (if eqF? (proj-reduce b) b)
        m (if eqF? (e/app* (e/get-app-fn m) fuel mode a b) m)
        wrap (fn [x] (if bind? (e/app* (e/get-app-fn t) α (:β v) x f) x))]
    {:bind? bind? :α α :m m :f f :fuel fuel :mode mode :a a :b b :wrap wrap
     :congr (fn [ps m2 pf]
              (let [t2 (wrap m2)
                    ob (option α)]
                (by ps gid "CljM.ans_congr"
                    [(:ty v) P t t2
                     (e/app* (const "congrArg" [one one]) ob (:ty v) m m2 (e/lam "z" ob (wrap (e/bvar 0)) :default) pf)]
                    [(mk t2)])))}))

(defn- eqF-chain-answer
  "[m2 pf]: the answer of `=` of chain ys and zs, true of a chain and itself
   (`CljM.eqF_chain_refl`), and of a chain with one element set and the chain the element at
   that index's (`CljM.eqF_chain_set`); h1, h2, hv the goals of the facts each asks."
  [{:keys [set? ys zs fuel mode h1 h2 hv]}]
  (if set?
    (let [[_ _ k w] (args ys)
          at (e/app* (const "CljM.eqF") (nat-lit 1) mode w (e/app* (const "List.getD" [lvl/zero]) V zs k vnil))]
      [(e/app* (const "ite" [one]) (option bool-ty) (nat-lt k (len zs)) (e/app* (const "Nat.decLt") k (len zs))
               at (e/app* (const "Option.some" [lvl/zero]) bool-ty btrue))
       (e/app* (const "CljM.eqF_chain_set") zs k w fuel (e/mvar h1) (e/mvar hv) (e/mvar h2))])
    [(e/app* (const "Option.some" [lvl/zero]) bool-ty btrue)
     (e/app* (const "CljM.eqF_chain_refl") ys fuel (e/mvar h1) (e/mvar h2))]))

(defn- eqF-chain
  "gid by `=` of a chain of values at fuel above its length: its answer when the other chain is
   it or it with one element set (`eqF-chain-answer`), else only that it answers
   (`CljM.eqF_chain_some`), the bind followed at any answer (`CljM.ans_bind_some`). Every
   element `CljM.eqTotV`: no double, whose `=` on a NaN makes no claim. nil otherwise."
  [ps gid {:keys [β P mk kind]} {:keys [bind? α m f fuel mode a b congr]}]
  (let [ys (first (args a))
        zs (when (= "CljM.lchain" (head-name b)) (first (args b)))
        set? (and zs (= "List.set" (head-name ys)) (= zs (second (args ys))))
        ;; the chain whose elements the lemma reads, and the facts it asks of them
        xs (if set? zs ys)
        [ps h1] (new-goal ps gid (eqb (e/app* (const "List.all" [lvl/zero]) V xs (const "CljM.eqTotV")) btrue))
        [ps h2] (new-goal ps gid (nat-lt (len xs) fuel))
        [ps hv] (if set? (new-goal ps gid (eqb (e/app (const "CljM.eqTotV") (last (args ys))) btrue)) [ps nil])]
    (when-let [ps (when-let [ps (fuel-fact ps h2 fuel)] (attempt #(cond-> (prove ps h1) hv (prove hv))))]
      (cond
        (or set? (= ys zs)) (let [[m2 pf] (eqF-chain-answer {:set? set? :ys ys :zs zs :fuel fuel :mode mode :h1 h1 :h2 h2 :hv hv})] (congr ps m2 pf))
        (not bind?) (when (= :some kind) (close ps gid (e/app* (const "CljM.eqF_chain_some") ys b fuel (e/mvar h1) (e/mvar h2))))
        :else (let [some-pf (e/app* (const "CljM.eqF_chain_some") ys b fuel (e/mvar h1) (e/mvar h2))
                    [ps k] (new-goal ps gid (e/forall' "q" α (mk (e/app f (e/bvar 0))) :default))
                    ps (close ps gid (e/app* (const "CljM.ans_bind_some") α β P m f some-pf (e/mvar k)))
                    [ps [g]] (run ps k '(intro q))]
                (prove ps g))))))

(defn- eqF-at-bound
  "gid at a fuel F known to be at least a numeral K (`fuel-bound`): argued at n + K for a local
   n with n + K = F (`CljM.ans_fuel`), which the step lemmas then take a step at a time
   (`eqF-step`). nil when no such K is shown."
  [ps gid {:keys [P mk]} {:keys [m fuel mode a b wrap]}]
  (let [[n _] (fuel-bound fuel)]
    (when (pos? n)
      (let [K (nat-lit n)
            [ps hk] (new-goal ps gid (nat-le K fuel))]
        (when-let [ps (fuel-fact ps hk fuel)]
          (let [at (fn [N] (wrap (e/app* (e/get-app-fn m) N mode a b)))
                Q (e/lam "N" nat (e/app P (at (e/bvar 0))) :default)
                [ps g] (new-goal ps gid (e/forall' "n" nat
                                                   (e/forall' "hn" (e/app* (const "Eq" [one]) nat (nat-add (e/bvar 0) K) fuel)
                                                              (mk (at (nat-add (e/bvar 1) K))) :default)
                                                   :default))
                ps (close ps gid (e/app* (const "CljM.ans_fuel") Q fuel K (e/mvar hk) (e/mvar g)))
                [ps [g]] (run ps g '(intro n hn))]
            (when-let [ps (fuel-lengths ps g fuel)]
              (prove ps (first (:goals ps))))))))))

(defn- by-eqF
  "gid, `P (Option.bind (CljM.eqF fuel mode a b) f) = true` (or of the eqF alone) with a fuel
   that is no numeral (an `=` of two states, its fuel their sizes): a chain's `=` by
   `eqF-chain`, a fuel by-eqF stepped by `eqF-step`, any other at a numeral below its fuel
   (`eqF-at-bound`); a keyword against a value no constructor by `CljM.eqF_kw`. nil otherwise."
  [ps gid v t]
  (let [{:keys [m fuel mode a b wrap congr] :as q} (eqF-view gid v t)]
    (cond
      ;; an index as simp writes it, so simp's proof of what it makes of the eqF has the term
      ;; as the goal has it: otherwise the kernel compares the two by evaluating both
      (not (identical? m (toNat-ofNat m)))
      (reduce-to ps gid ((:mk v) (wrap (toNat-ofNat m))))
      ;; a keyword against a value that is no constructor (an element of a list parameter)
      (and fuel (some-> (nat-val fuel) pos?) (= 0 (nat-val mode)) (= "CljM.V.vkw" (head-name a))
           (not (e/has-loose-bvars? m)) (not (.startsWith (str (head-name b)) "CljM.V.")))
      (let [s (first (args a))]
        (congr ps (e/app* (const "Option.some" [lvl/zero]) bool-ty (e/app* (const "CljM.kwEqB") s b))
               (e/app* (const "CljM.eqF_kw") s b (nat-lit (dec (nat-val fuel))))))
      (or (nil? fuel) (some? (nat-val fuel)) (e/has-loose-bvars? m)) nil
      (and (= 0 (nat-val mode)) (= "CljM.lchain" (head-name a))) (eqF-chain ps gid v q)
      (fuel-stepped? fuel) (when (own-fuel? fuel) (eqF-step ps gid congr m))
      :else (eqF-at-bound ps gid v q))))

(defn- finite-bind
  "gid, `P (Option.bind m f) = true`, m an answer over a few Bool parameters alone
   (writ.lean.clj-model.finite): m shown to answer by evaluation, and f applied to its answer
   as the term it is (`CljM.ans_bind_getD`), not split into the cases of the parameters it
   reads. nil when m is no such term, or does not answer at some value of them."
  [ps gid {:keys [β P mk]} α m f]
  (let [lctx (:lctx (goal ps gid))]
    (when-let [d (when (fin/finite? (:env ps) lctx m) (fin/default-of α))]
      (when-let [h (fin/answers-proof (:env ps) lctx α m)]
        (by ps gid "CljM.ans_bind_getD" [α β P m f d h]
            [(mk (beta (e/app f (e/app* (const "Option.getD" [lvl/zero]) α m d))))])))))

(declare prove-bind*)

(defn- prove-bind
  "gid, `P (Option.bind m f) = true`."
  [ps gid {:keys [mk] :as v} t]
  (let [[_ _ m f] (args t)
        m (beta m)
        α (first (args t))]
    (case (head-name m)
      "Option.some" (reduce-to ps gid (mk (beta (e/app f (last (args m))))))
      "Option.none" (refute ps gid)
      (or (finite-bind ps gid v α m f)
          (prove-bind* ps gid v t)))))

(defn- prove-bind*
  "prove-bind of a first part m that is neither some nor none, nor over Bool parameters alone."
  [ps gid {:keys [β P mk] :as v} t]
  (let [[α _ m f] (args t)
        m (beta m)
        bind (e/get-app-fn t)
        mk-bind (fn [ty1 ty2 x g] (e/app* bind ty1 ty2 x g))]
    (case (head-name m)
      "Option.bind" (let [[α0 _ m0 g0] (args m)]
                      (by ps gid "CljM.ans_bind_assoc" [α0 α β P m0 g0 f]
                          [(mk (mk-bind α0 β m0 (e/lam "x" α0 (mk-bind α β (beta (e/app g0 (e/bvar 0))) f) :default)))]))
      "Bool.rec" (let [[_ a b c] (args m)]
                   (by ps gid "CljM.ans_bind_cond" [α β P a b c f]
                       [(mk (e/app* (const "Bool.rec" [one]) (e/lam "_" bool-ty (option β) :default)
                                    (mk-bind α β a f) (mk-bind α β b f) c))]))
      "ite" (let [[_ p inst a b] (args m)]
              (by ps gid "CljM.ans_bind_ite" [α β P p inst a b f]
                  [(mk (e/app* (const "ite" [one]) (option β) p inst (mk-bind α β a f) (mk-bind α β b f)))]))
      ;; every? over a list: each element answers, then the answer is computed from theirs
      "CljM.allL" (let [[γ g xs] (args m)
                        x (e/bvar 0)
                        all (fn [body] (e/app* (const "List.all" [lvl/zero]) γ xs (e/lam "x" γ body :default)))
                        answers (all (e/app* (const "Option.isSome" [lvl/zero]) V (e/app g x)))
                        truths (all (e/app (const "CljM.truthy")
                                           (e/app* (const "Option.getD" [lvl/zero]) V (e/app g x) vnil)))]
                    (by ps gid "CljM.ans_bind_allL" [γ β P g xs f]
                        [(eqb answers btrue) (mk (beta (e/app f truths)))]))
      ;; every? itself: unfolded to its traversal (simp would rewrite the element function too,
      ;; under its binder, at a cost that grows with it), the traversal of a vector to allL
      ("CljM.every" "CljM.everyC")
      (if-let [m2 (unfold-op ps gid m)]
        (reduce-to ps gid (mk (mk-bind α β m2 f)))
        (or (simp-bind ps gid v t ['CljM.everyC_lchain])
            (simp-bind ps gid v t)))
      "dite" (or (by-dite ps gid v t m (fn [x] (mk-bind α β x f))) (simp-bind ps gid v t))
      ;; at a fuel that is no numeral, unfolded rather than simplified: simp unfolds eqF to a
      ;; `dite` whose equation with eqF the kernel checks by evaluating both sides' whole
      ;; comparison (writ-c7d.155)
      ;; simp where it computes the eqF (as before by-eqF); by-eqF first at a fuel by-eqF made
      "CljM.eqF" (if (own-fuel? (first (args m)))
                   (or (by-eqF ps gid v t) (simp-bind ps gid v t))
                   (or (attempt #(simp-bind ps gid v t)) (by-eqF ps gid v t) (fail! "an = it cannot compute" {:m m})))
      (simp-bind ps gid v t))))

(declare prove-all prove-any)

(defn- prove-or
  "gid, `x || y = true`: a side shown without a split, else after splitting on a condition
   inside, else the right side."
  [ps gid v t]
  (let [[x y] (args t)]
    (or (binding [*no-split* true]
          (or (attempt #(by ps gid "CljM.or_true_left" [x y] [(eqb x btrue)]))
              (attempt #(by ps gid "CljM.or_true_right" [x y] [(eqb y btrue)]))))
        ;; which side holds may hang on a condition inside: split on it first
        (when-not *no-split* (attempt #(by-app-cond ps gid v t)))
        (by ps gid "CljM.or_true_right" [x y] [(eqb y btrue)]))))

(defn- prove-bool-op
  "gid, `t = true` by t's head (a literal, a connective, decide, every? or some), or nil."
  [ps gid v t]
  (case (head-name t)
    "Bool.true" (close ps gid (refl btrue))
    "Bool.false" (refute ps gid)
    "Bool.and" (let [[x y] (args t)] (by ps gid "CljM.and_true_of" [x y] [(eqb x btrue) (eqb y btrue)]))
    "Bool.or" (prove-or ps gid v t)
    "Bool.not" (let [[x] (args t)
                     [ps id] (new-goal ps gid (e/app* (const "Eq" [one]) bool-ty x bfalse))]
                 (prove-false (close ps gid (e/app* (const "CljM.not_true_of") x (e/mvar id))) id))
    "Decidable.decide" (let [[p inst] (args t)
                             [ps id] (new-goal ps gid p)]
                         (prove-prop (close ps gid (e/app* (const "CljM.decide_true_of") p inst (e/mvar id))) id))
    "List.all" (prove-all ps gid)
    "List.any" (prove-any ps gid)
    nil))

(defn- prove-bool
  "gid, `t = true` for a Bool t."
  [ps gid {:keys [t] :as v}]
  (or (when-let [h (hyp-of ps gid (eqb t btrue))] (close ps gid (e/fvar h)))
      (attempt #(prove-bool-op ps gid v t))
      (by-simp ps gid v)
      (by-unfold ps gid v t)
      (by-app-cond ps gid v t)
      (by-opt-split ps gid v t)
      ;; a Bool nothing computes may still sit on a path its conditions rule out
      (attempt #(refute ps gid))
      (fail! "a Bool it cannot show true" {:t t})))

(defn- prove-false
  "gid, `c = false`, without a split: a literal, a hypothesis, or a decision omega refutes."
  [ps gid]
  (step!)
  (let [[_ c _] (args (:type (goal ps gid)))]
    (or (when (= "Bool.false" (head-name c)) (close ps gid (refl bfalse)))
        (when-let [h (hyp-of ps gid (e/app* (const "Eq" [one]) bool-ty c bfalse))] (close ps gid (e/fvar h)))
        (when (= "Decidable.decide" (head-name c))
          (let [[p inst] (args c)
                [ps id] (new-goal ps gid (e/app (const "Not") p))]
            (attempt #(prove-prop (close ps gid (e/app* (const "CljM.decide_false_of") p inst (e/mvar id))) id))))
        ;; an op on values (two keywords compared): computed
        (when-let [[c2 pf] (simp-e ps gid c)]
          (when (= "Bool.false" (head-name c2))
            (close ps gid (or pf (refl bfalse)))))
        (fail! "a Bool it cannot show false"))))

(defn- prove-any
  "gid, `List.any l p = true` (some), l a (range n): p at an index below n, a Nat of the context
   (a state's field, as the token's node) or 0, whichever is shown first (`CljM.any_range0_of`);
   nil otherwise."
  [ps gid]
  (step!)
  (let [[_ l _] (args (:type (goal ps gid)))
        [_ lst p] (args l)]
    (when (range0? lst)
      (let [n (last (args lst))
            ks (concat (keep (fn [[id d]] (when (and (= :local (:tag d)) (= nat (:type d))) (e/fvar id)))
                             (sort-by key (:lctx (goal ps gid))))
                       [(nat-lit 0)])]
        (some (fn [k]
                (attempt
                 #(let [[ps lt] (new-goal ps gid (nat-lt k n))
                        [ps gs] (run ps lt '(omega))
                        _ (when (seq gs) (fail! "no index"))
                        [ps h] (new-goal ps gid (eqb (uncomp (e/app p (e/app (const "Int.ofNat") k))) btrue))
                        ps (close ps gid (e/app* (const "CljM.any_range0_of") p n k (e/mvar lt) (e/mvar h)))]
                    (prove ps h))))
              ks)))))

(defn- prove-elem
  "gid, `p x = true` for an element x: the application reduced, then proved."
  [ps gid]
  (let [[_ l _] (args (:type (goal ps gid)))]
    (reduce-to ps gid (eqb (beta l) btrue))))

(defn- enum?
  "Is t an inductive all of whose constructors take nothing (a choice of literals)?"
  [env t]
  (when (e/const? t)
    (let [ci (env/lookup env (e/const-name t))]
      (and ci (= :induct (:kind ci)) (seq (:ctors ci))
           (every? #(not= :forall (e/tag (:type (env/lookup env %)))) (:ctors ci))))))

(defn- range0? [lst]
  (and (= "CljM.rangeL" (head-name lst))
       (let [[i s] (args lst)] (and (= 0 (int-lit i)) (= 1 (int-lit s))))))

(defn- prove-all
  "gid, `List.all l p = true`, through the shape of l."
  [ps gid]
  (step!)
  (let [[_ l _] (args (:type (goal ps gid)))
        [α lst p] (args l)
        all-eq (fn [ty xs q] (eqb (e/app* (const "List.all" [lvl/zero]) ty xs q) btrue))
        elem (fn [ps id] (prove-elem ps id))]
    (case (head-name lst)
      "List.nil" (close ps gid (e/app* (const "CljM.all_nil_of") α p))
      "List.cons" (let [[_ x xs] (args lst)
                        [ps h1] (new-goal ps gid (eqb (e/app p x) btrue))
                        [ps h2] (new-goal ps gid (all-eq α xs p))
                        ps (close ps gid (e/app* (const "CljM.all_cons_of") α p x xs (e/mvar h1) (e/mvar h2)))]
                    (prove-all (elem ps h1) h2))
      "HAppend.hAppend" (let [[_ _ _ _ xs ys] (args lst)
                              [ps h1] (new-goal ps gid (all-eq α xs p))
                              [ps h2] (new-goal ps gid (all-eq α ys p))
                              ps (close ps gid (e/app* (const "CljM.all_append_of") α p xs ys (e/mvar h1) (e/mvar h2)))]
                          (prove-all (prove-all ps h1) h2))
      "List.set" (let [[_ xs k x] (args lst)
                       [ps h1] (new-goal ps gid (all-eq α xs p))
                       [ps h2] (new-goal ps gid (eqb (e/app p x) btrue))
                       ps (close ps gid (e/app* (const "CljM.all_set_of") α p xs k x (e/mvar h1) (e/mvar h2)))]
                   (elem (prove-all ps h1) h2))
      "List.map" (let [[α0 _ g xs] (args lst)
                       q (e/lam "x" α0 (e/app p (e/app g (e/bvar 0))) :default)
                       [ps h] (new-goal ps gid (all-eq α0 xs q))]
                   (prove-all (close ps gid (e/app* (const "CljM.all_map_of") α0 α p g xs (e/mvar h))) h))
      (if (range0? lst)
        (let [n (last (args lst))
              ty (e/forall' "k" (const "Nat")
                            (e/forall' "hk" (e/app* (const "LT.lt" [lvl/zero]) (const "Nat") (const "instLTNat") (e/bvar 0) n)
                                       (eqb (e/app p (e/app (const "Int.ofNat") (e/bvar 1))) btrue) :default) :default)
              [ps h] (new-goal ps gid ty)
              ps (close ps gid (e/app* (const "CljM.all_range0_of") p n (e/mvar h)))
              [ps [g]] (run ps h '(intro k hk))]
          (elem ps g))
        (let [[ps h] (new-goal ps gid (e/forall' "x" α (eqb (e/app p (e/bvar 0)) btrue) :default))
              ps (close ps gid (e/app* (const "CljM.all_of_forall") α p lst (e/mvar h)))
              [ps [g]] (run ps h '(intro x))]
          (or (attempt #(elem ps g))
              ;; an element of a choice of literals (a law's enum data type): each literal
              (if (enum? (:env ps) α)
                (let [[ps gs] (run ps g '(cases x))]
                  (reduce elem ps gs))
                (elem ps g))))))))

(def ^:dynamic *trace*
  "Not part of the proof: nil, or an atom of a vector each goal `prove` takes and each failure is appended to, as
   [ps gid] and [:fail message]: what to read when the tactic fails on a goal it should close."
  nil)

(defn- prove-val
  "gid, `truthy t = true` for a value t."
  [ps gid v t hn]
  (cond
    (= "CljM.V.vbool" hn) (reduce-to ps gid (eqb (first (args t)) btrue))
    (= "CljM.V.vnil" hn) (refute ps gid)
    (and hn (.startsWith ^String hn "CljM.V.v")) (close ps gid (refl btrue))
    ;; some's answer: simp reads its truthiness as List.any over the list
    (= "CljM.firstTruthy" hn)
    (let [ty (:type (goal ps gid))]
      (or (when-let [[p2 pf] (simp-e ps gid ty)]
            (when (and pf (= "Eq" (head-name p2)) (= "List.any" (head-name (second (args p2)))))
              (let [[ps id] (new-goal ps gid p2)]
                (prove (close ps gid (e/app* (const "Eq.mpr" [lvl/zero]) ty p2 pf (e/mvar id))) id))))
          (fail! "a value it cannot compute" {:t t})))
    :else (or (by-simp ps gid v) (by-app-cond ps gid v t) (by-opt-split ps gid v t)
              (fail! "a value it cannot compute" {:t t}))))

(defn- prove-term
  "gid, `P t = true` for an answer t an op computes: an `if` on a Prop by its decided branch,
   `=` at a fuel that is no numeral stepped by its shape's lemma (as in prove-bind), any other
   op by simp or its unfolding."
  [ps gid v t hn]
  (or (case hn
        "dite" (by-dite ps gid v t t identity)
        "CljM.eqF" (when (own-fuel? (first (args t))) (by-eqF ps gid v t))
        nil)
      (by-simp ps gid v)
      (when (= "CljM.eqF" hn) (by-eqF ps gid v t))
      (when-not (= "dite" hn)
        (or (by-unfold ps gid v t) (by-app-cond ps gid v t) (by-opt-split ps gid v t)))
      (fail! "a term it cannot compute" {:t t})))

(defn- prove-answer
  "gid, `P t = true` for an optional answer t (`isSome t`, or the truthiness of its value)."
  [ps gid {:keys [kind] :as v} t hn]
  (case hn
    "Option.some" (if (= :some kind)
                    (close ps gid (refl btrue))
                    (reduce-to ps gid (eqb (e/app (const "CljM.truthy") (last (args t))) btrue)))
    "Option.none" (refute ps gid)
    "Option.bind" (prove-bind ps gid v t)
    ;; every? itself, as in prove-bind: unfolded, its vector's traversal to allL
    ("CljM.every" "CljM.everyC")
    (or (by-unfold ps gid v t) (by-simp ps gid v ['CljM.everyC_lchain]) (by-simp ps gid v)
        (fail! "an every? it cannot compute" {:t t}))
    (prove-term ps gid v t hn)))

(defn- finite-goal
  "gid closed by evaluation when it is `x = true` for x over a few Bool parameters alone
   (writ.lean.clj-model.finite) and the facts on the path make it so; else nil."
  [ps gid]
  (let [{:keys [type lctx]} (goal ps gid)
        [α x b] (when (= "Eq" (head-name type)) (args type))]
    (when (and (= bool-ty α) (= btrue b) (fin/finite? (:env ps) lctx x))
      (some->> (fin/decide-proof (:env ps) lctx x btrue) (close ps gid)))))

(defn- prove-goal
  [ps gid]
  (or (finite-goal ps gid) (prove-goal* ps gid)))

(defn- prove-goal*
  [ps gid]
  (let [{:keys [kind t] :as v} (or (view (:type (goal ps gid))) (fail! "not a goal `P t = true`"))
        t (beta t)
        v (assoc v :t t)
        hn (head-name t)]
    (cond
      (and (= "Bool.rec" hn) (= 4 (count (args t)))) (prove-cond ps gid v (args t))
      (= "ite" hn) (prove-ite ps gid v (args t))
      (= :bool kind) (prove-bool ps gid v)
      (= :val kind) (prove-val ps gid v t hn)
      :else (prove-answer ps gid v t hn))))

(defn- prove
  "ps with goal gid, `P t = true`, closed, or a tactic error. A goal (its type and context) it
   failed on before, in the same mode (`*no-split*`, `*any-literal*`), fails again at once: the
   walk is a function of them, and a speculative attempt that fails (an every? tried true with
   splits) meets the same goal again later on the path (writ-c7d.156). A failure for want of
   steps is not kept: with fewer left it may differ."
  [ps gid]
  (when *trace* (swap! *trace* conj [ps gid]))
  (step!)
  (let [k (when *failed* (some->> (context-key ps gid) (vector :prove *no-split* *any-literal*)))]
    (when (and k (contains? @*failed* k)) (fail! "a goal it failed on before"))
    (try (or (prove-goal ps gid) (fail! "a step that neither proved its goal nor failed"))
         (catch clojure.lang.ExceptionInfo ex
           (when (and k (not-any? #(or (config/budget-error? %) (::out-of-steps (ex-data %)))
                                  (take-while some? (iterate ex-cause ex))))
             (swap! *failed* conj k))
           (throw ex)))))

(defn total-tactic
  "`clj_model_total`: prove the current goal, `P t = true` (`Option.isSome t`, the truthiness
   of an answer or a value, or a Bool), by following t (see the namespace doc). Fails, leaving
   the goal, when some condition is neither decided nor split, a branch that does not answer
   is not refuted, or `max-steps` run out."
  [ps _]
  (let [[gid & more] (:goals ps)]
    (when-not gid (fail! "no goals"))
    (install!)
    (let [ps (binding [*fuel* (atom max-steps) *no-split* false *simp-cache* (atom {}) *failed* (atom #{})
                                fin/*proofs* (atom {})] (prove ps gid))]
      (assoc ps :goals (vec more)))))

(a/register-tactic! 'clj_model_total total-tactic)

nil
