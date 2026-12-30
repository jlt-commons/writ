(ns writ.lean.clj-model.data-ind-tactics
  "Custom Lean tactics and expression utilities supporting structural induction over
   recursive `data` values (`writ.lean.clj-model.data-ind`).

   UNTRUSTED proof helper: every proof term built here is checked by `writ.kernel`."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.tactic.basic :as basic]
            [writ.lean.tactic.proof :as tp]
            [writ.lean.clj-model.proof :as proof]))

(defn nm [s] (name/from-string (str s)))
(defn present? [s] (some? (env/lookup (a/env) (nm s))))
(defn const-str [x] (when (e/const? x) (name/->string (e/const-name x))))
(defn short-name [s] (last (str/split (str s) #"\.")))

(def ^:dynamic *ret-lemmas*
  "Map of callee-name → {:thm str :k int :pos int :arg-encs [enc-or-nil …]}."
  {})

(def ^:dynamic *data-types*
  "Map of D-str → wenc-str bound while `clj_model_cases_data` runs."
  {})

(def ^:dynamic *eqf-refl-lemmas*
  "Map of D-str → {:wenc str :eqf-thm str :ctor-patterns [...]}"
  {})

(def scalar-enc-syms
  '[CljM.encInt CljM.encNat CljM.encBool CljM.encString CljM.encKw CljM.encSym])

;; ── Expression utilities ────────────────────────────────────────────────────────────────

(defn strip-foralls [t]
  (loop [x t bs []]
    (if (e/forall? x)
      (recur (e/forall-body x) (conj bs [(e/forall-name x) (e/forall-type x)]))
      [bs x])))

(defn eq-sides [x]
  (let [[h args] (e/get-app-fn-args x)]
    (when (and (= "Eq" (const-str h)) (= 3 (count args)))
      [(nth args 1) (nth args 2)])))

(defn fix-app? [x]
  (let [[h args] (e/get-app-fn-args x)]
    (when-let [s (const-str h)]
      (when-let [[_ k] (re-matches #"CljM\.fix(\d)" s)]
        (let [k (parse-long k)]
          (when (= (count args) (+ 3 k))
            {:k k :F (nth args 0) :fuel (nth args 1) :tag (nth args 2)
             :args (vec (drop 3 args)) :expr x}))))))

(defn walk-expr
  "Walk subterms of `x` (DAG-deduplicated), calling `(f sub)` on each."
  [x f]
  (let [seen (java.util.IdentityHashMap.)]
    (letfn [(go [t]
              (when-not (.containsKey seen t)
                (.put seen t true)
                (f t)
                (case (e/tag t)
                  :app (do (go (e/app-fn t)) (go (e/app-arg t)))
                  :lam (do (go (e/lam-type t)) (go (e/lam-body t)))
                  :forall (do (go (e/forall-type t)) (go (e/forall-body t)))
                  :let (do (go (e/let-type t)) (go (e/let-value t)) (go (e/let-body t)))
                  :proj (go (e/proj-struct t))
                  :mdata (go (e/mdata-expr t))
                  nil)))]
      (go x))))

(defn- collect-fix-calls [x F]
  (let [out (volatile! [])]
    (walk-expr x (fn [t]
                   (when-let [fc (fix-app? t)]
                     (when (= F (:F fc)) (vswap! out conj fc)))))
    @out))

;; ── Fast Nat bound prover ───────────────────────────────────────────────────────────────

(defn- wenc-eqns-in [env t]
  (let [wencs (volatile! #{})]
    (walk-expr t (fn [sub]
                   (when-let [cn (const-str sub)]
                     (when (str/starts-with? cn "CljM.wenc_") (vswap! wencs conj cn)))))
    (vec (mapcat (fn [w]
                   (take-while some?
                               (map #(let [en (str w ".eq_" %)]
                                       (when (env/lookup env (nm en)) (symbol en)))
                                    (iterate inc 1))))
                 @wencs))))

(defn- non-budget-nil
  "Run `(f)`, returning nil on non-budget errors while propagating budget/timeout errors."
  [f]
  (try (f)
       (catch Throwable th
         (when (config/budget-error? th) (throw th))
         nil)))

(defn- run-tac-safe [ps tac]
  (non-budget-nil #(a/run-tactic ps tac)))

(defn- prove-nat-bound
  "Prove Nat inequality `prop` in goal `g`'s context via `omega` or targeted `size`/`weight`
   `simp` + `omega` (falling back to `clj_model` only if needed)."
  [env g prop]
  (non-budget-nil
   #(let [[ps0 _] (tp/start-proof env prop)
          nid (inc (apply max 1 (keys (:lctx g))))
          [ps1 root] (tp/fresh-mvar (assoc ps0 :goals [] :next-id nid) prop (:lctx g))
          ps (assoc ps1 :root-mvar root)
          syms (vec (concat ['CljM.size 'CljM.weight] scalar-enc-syms (wenc-eqns-in env prop)))
          done (or (run-tac-safe ps '(omega))
                   (let [p2 (or (run-tac-safe ps (list 'simp syms)) ps)]
                     (or (when (empty? (:goals p2)) p2)
                         (run-tac-safe p2 '(omega))
                         (let [p3 (or (run-tac-safe p2 (list 'simp [(symbol proof/simp-set)])) p2)]
                           (if (empty? (:goals p3)) p3 (run-tac-safe p3 '(omega)))))))]
      (when (and done (empty? (:goals done)))
        ((requiring-resolve 'writ.lean.tactic.extract/extract) done)))))

;; ── Tactic 1: rewrite recursive fix<k> calls using fuel-independence IHs ────────────────

(defn- fuel-ih-info [d]
  (let [[bs body] (strip-foralls (:type d))]
    (when (= 4 (count bs))
      (when-let [[lhs rhs] (eq-sides body)]
        (let [fl (fix-app? lhs) fr (fix-app? rhs)]
          (when (and fl fr (= (:F fl) (:F fr))
                     (= (e/bvar 3) (:fuel fl)) (= (e/bvar 2) (:fuel fr)))
            {:id (:id d) :name (:name d) :F (:F fl) :args (:args fl)}))))))

(defn- try-rw-fuel-pair [ps {:keys [g d lc rc]}]
  (when (not= (:fuel lc) (:fuel rc))
    (let [t1 (e/instantiate1 (e/forall-body (:type d)) (:fuel lc))
          t2 (e/instantiate1 (e/forall-body t1) (:fuel rc))
          p1 (e/forall-type t2)
          p2 (e/forall-type (e/forall-body t2))]
      (when-let [pf1 (prove-nat-bound (:env ps) g p1)]
        (when-let [pf2 (prove-nat-bound (:env ps) g p2)]
          (let [eq-pf (e/app* (e/fvar (:id d)) (:fuel lc) (:fuel rc) pf1 pf2)]
            (non-budget-nil #(basic/rewrite ps eq-pf false))))))))

(defn- rw-fuel-ih-for-local [ps {:keys [g lhs rhs]} d]
  (when-let [{:keys [F args]} (fuel-ih-info d)]
    (let [ih-args (mapv #(e/instantiate % (vec (repeat 4 (e/bvar 0)))) args)
          lcalls (filter #(= ih-args (:args %)) (collect-fix-calls lhs F))
          rcalls (filter #(= ih-args (:args %)) (collect-fix-calls rhs F))]
      (first (for [lc lcalls rc rcalls
                   :let [ps2 (try-rw-fuel-pair ps {:g g :d d :lc lc :rc rc})]
                   :when ps2]
               ps2)))))

(defn- rw-fuel-ih-once [ps]
  (let [g (tp/current-goal ps)
        [lhs rhs] (eq-sides (:type g))]
    (when (and lhs rhs)
      (let [goal-ctx {:g g :lhs lhs :rhs rhs}]
        (some #(rw-fuel-ih-for-local ps goal-ctx (val %)) (:lctx g))))))

(defn- rw-fuel-ih-tactic [ps _]
  (loop [ps ps]
    (if (empty? (:goals ps))
      ps
      (if-let [ps2 (rw-fuel-ih-once ps)] (recur ps2) ps))))

;; ── Tactic 1b: rewrite recursive `CljM.eqF` calls using `eqF_refl` IHs ──────────────────

(defn- eqf-ih-info [d]
  (let [[bs body] (strip-foralls (:type d))]
    (when (= 2 (count bs))
      (when-let [[lhs _] (eq-sides body)]
        (let [[h args] (e/get-app-fn-args lhs)]
          (when (and (= "CljM.eqF" (const-str h)) (= 4 (count args))
                     (= (e/bvar 1) (nth args 0)) (= (nth args 2) (nth args 3)))
            {:id (:id d) :x (e/instantiate (nth args 2) [(e/bvar 0) (e/bvar 0)])}))))))

(defn- find-eqf-fuel [goal-type x]
  (let [hit (volatile! nil)]
    (walk-expr goal-type
               (fn [t]
                 (when-not @hit
                   (let [[h args] (e/get-app-fn-args t)]
                     (when (and (= "CljM.eqF" (const-str h)) (= 4 (count args))
                                (= x (nth args 2)) (= x (nth args 3)))
                       (vreset! hit (nth args 0)))))))
    @hit))

(defn- rw-eqf-ih-once [ps]
  (let [g (tp/current-goal ps)]
    (some (fn [[_ d]]
            (when-let [{:keys [id x]} (eqf-ih-info d)]
              (when-let [m (find-eqf-fuel (:type g) x)]
                (let [p1 (e/forall-type (e/instantiate1 (e/forall-body (:type d)) m))]
                  (when-let [pf (prove-nat-bound (:env ps) g p1)]
                    (non-budget-nil #(basic/rewrite ps (e/app* (e/fvar id) m pf) false)))))))
          (:lctx g))))

(defn- rw-eqf-ih-tactic [ps _]
  (loop [ps ps steps 0]
    (if (or (empty? (:goals ps)) (>= steps 12))
      ps
      (if-let [ps2 (rw-eqf-ih-once ps)] (recur ps2 (inc steps)) ps))))

;; ── Tactic 2: destructure c.ret existentials & rewrite everywhere ───────────────────────

(defn- exists-app? [t]
  (let [[h args] (e/get-app-fn-args t)]
    (when (and (= "Exists" (const-str h)) (= 2 (count args)))
      {:type (nth args 0) :pred (nth args 1)})))

(defn- rw-everywhere [ps eq-id]
  (let [eq-fvar (e/fvar eq-id)
        ps (or (non-budget-nil #(basic/rewrite ps eq-fvar false)) ps)
        g (tp/current-goal ps)]
    (if-not g
      ps
      (reduce (fn [ps hid]
                (if (= hid eq-id)
                  ps
                  (or (non-budget-nil #(basic/rewrite ps eq-fvar false hid)) ps)))
              ps (vec (keys (:lctx g)))))))

(defn- peel-witness [lhs rhs]
  (cond
    (= rhs (e/bvar 0)) lhs
    (and (e/app? lhs) (e/app? rhs))
    (let [[lh largs] (e/get-app-fn-args lhs)
          [rh rargs] (e/get-app-fn-args rhs)]
      (when (and (= lh rh) (= (count largs) (count rargs)))
        (let [diffs (filter (fn [[la ra]] (not= la ra)) (map vector largs rargs))]
          (when (= 1 (count diffs))
            (peel-witness (ffirst diffs) (second (first diffs)))))))
    :else nil))

(defn- peel-enc [env arg enc]
  (if-not enc
    arg
    (let [[h args] (e/get-app-fn-args arg)]
      (if (and (= enc (const-str h)) (= 1 (count args)))
        (first args)
        (when-let [ci (env/lookup env (nm enc))]
          (when (and (env/def? ci) (e/lam? (:value ci)))
            (peel-witness arg (e/lam-body (:value ci)))))))))

(defn- data-ctor-app? [arg]
  (let [[h as] (e/get-app-fn-args arg)]
    (when (and (= 1 (count as)) (contains? (set (vals *data-types*)) (const-str h)))
      (let [ih (const-str (e/get-app-fn (first as)))]
        (boolean (and ih (some #(str/starts-with? ih (str % ".")) (keys *data-types*))))))))

(defn- match-ret-sub [env done sub]
  (when (and (e/app? sub) (not (contains? done sub)))
    (let [[h args] (e/get-app-fn-args sub)]
      (when-let [{:keys [thm k pos arg-encs]} (get *ret-lemmas* (const-str h))]
        (when (and (= k (count args)) (not (data-ctor-app? (nth args pos))))
          (let [unwrapped (mapv #(peel-enc env %1 %2) args arg-encs)]
            (when (every? some? unwrapped)
              {:thm thm :args unwrapped :arg-encs arg-encs :call sub})))))))

(defn- find-ret-call [env g]
  (let [done (into #{} (keep #(first (eq-sides (:type (val %))))) (:lctx g))
        hit (volatile! nil)
        scan (fn [t] (walk-expr t #(when-not @hit
                                     (when-let [m (match-ret-sub env done %)]
                                       (vreset! hit m)))))]
    (scan (:type g))
    (doseq [[_ d] (:lctx g) :when (not @hit)] (scan (:type d)))
    @hit))

(defn- first-new-eq-id [lctx before]
  (first (keep (fn [[id d]] (when (and (not (before id)) (eq-sides (:type d))) id)) lctx)))

(defn- destr-exists-hyp-once [ps]
  (let [g (tp/current-goal ps)]
    (some (fn [[fid d]]
            (when (exists-app? (:type d))
              (let [before (set (keys (:lctx g)))]
                (non-budget-nil
                 #(let [ps2 (basic/rcases-term ps (e/fvar fid) [(symbol (str "_dr_" fid)) (symbol (str "_dh_" fid))])
                        eq-id (first-new-eq-id (:lctx (tp/current-goal ps2)) before)]
                    (if eq-id (rw-everywhere ps2 eq-id) ps2))))))
          (:lctx g))))

(defn- unfold-arg-encs-and-rw [ps3 arg-encs h-nm]
  (let [wencs (set (vals *data-types*))
        enc-ctors (vec (keep #(let [cn (str % ".ctor_x")]
                                (when (and % (not (wencs %)) (env/lookup (:env ps3) (nm cn))) (symbol cn)))
                             arg-encs))]
    (if (empty? enc-ctors)
      ps3
      (let [ps4 (or (run-tac-safe ps3 (list 'simp 'only enc-ctors 'at h-nm)) ps3)
            eq-id4 (first (keep (fn [[id d4]] (when (= (str h-nm) (str (:name d4))) id))
                                (:lctx (tp/current-goal ps4))))]
        (if eq-id4 (rw-everywhere ps4 eq-id4) ps4)))))

(defn- destr-ret-once [ps]
  (or (destr-exists-hyp-once ps)
      (let [g (tp/current-goal ps)]
        (when-let [{:keys [thm args arg-encs]} (find-ret-call (:env ps) g)]
          (let [before (set (keys (:lctx g)))
                ex-pf (apply e/app* (e/const' (nm thm) []) args)
                idx (count before)
                h-nm (symbol (str "_hr" idx))]
            (non-budget-nil
             #(let [ps2 (basic/rcases-term ps ex-pf [(symbol (str "_r" idx)) h-nm])
                    eq-id (first-new-eq-id (:lctx (tp/current-goal ps2)) before)]
                (if-not eq-id
                  ps2
                  (let [ps3 (rw-everywhere ps2 eq-id)]
                    (if (= (:goals ps3) (:goals ps2))
                      (unfold-arg-encs-and-rw ps3 arg-encs h-nm)
                      ps3))))))))))

(defn- destr-ret-tactic [ps _]
  (loop [ps ps steps 0]
    (if (or (empty? (:goals ps)) (>= steps 16))
      ps
      (if-let [ps2 (destr-ret-once ps)] (recur ps2 (inc steps)) ps))))

;; ── Tactic 3: case-split a stuck D local ────────────────────────────────────────────────

(def ^:private non-inspecting-ops
  #{"CljM.eq" "CljM.eqS" "CljM.sameV" "CljM.sameS" "CljM.weight" "CljM.size" "Option.some" "Eq"})

(defn- inspecting-head? [hn]
  (and hn
       (not (contains? non-inspecting-ops hn))
       (not (contains? *ret-lemmas* hn))
       (not (contains? (set (vals *data-types*)) hn))
       (or (str/starts-with? hn "CljM.") (str/starts-with? hn "clj."))))

(defn- wenc-fvar-in [dlocals arg]
  (let [[h as] (e/get-app-fn-args arg)]
    (when (and (= 1 (count as)) (e/fvar? (first as)))
      (let [fid (e/fvar-id (first as))]
        (when (= (get dlocals fid) (const-str h)) fid)))))

(defn- find-stuck-data-fvar [g]
  (let [dlocals (into {} (keep (fn [[fid d]]
                                 (when-let [wenc (get *data-types* (const-str (:type d)))]
                                   [fid wenc])))
                      (:lctx g))]
    (when (seq dlocals)
      (let [hit (volatile! nil)]
        (walk-expr (:type g)
                   (fn [sub]
                     (when (and (not @hit) (e/app? sub))
                       (let [[h args] (e/get-app-fn-args sub)]
                         (when (inspecting-head? (const-str h))
                           (when-let [fid (some #(wenc-fvar-in dlocals %) args)]
                             (vreset! hit fid)))))))
        @hit))))

(defn- cases-data-tactic [ps _]
  (if-let [g (tp/current-goal ps)]
    (if-let [fid (find-stuck-data-fvar g)]
      (basic/cases ps fid)
      (throw (ex-info "no stuck data local" {:kind :tactic-error})))
    (throw (ex-info "No goals" {:kind :tactic-error}))))

;; ── Tactic 4: close `∃ r, lhs = rhs[r]` by witness peeling ──────────────────────────────

(defn- build-exists-proof [ps g {:keys [type pred body witness]}]
  (let [u (e/sort-level (#'basic/whnf-in-goal ps (:lctx g)
                                              (#'basic/infer-in-goal ps (:lctx g) type)))
        [eq-head eq-args] (e/get-app-fn-args body)
        eq-u (first (e/const-levels eq-head))
        rfl-ty (nth eq-args 0)
        rfl-pf (e/app* (e/const' (nm "Eq.refl") [eq-u]) rfl-ty (e/instantiate1 (nth eq-args 1) witness))]
    (e/app* (e/const' (nm "Exists.intro") [u]) type pred witness rfl-pf)))

(defn- intro-exists-tactic [ps _]
  (let [g (tp/current-goal ps)
        ex (when g (exists-app? (:type g)))
        pred (:pred ex)
        body (when (and pred (e/lam? pred)) (e/lam-body pred))
        [lhs rhs] (when body (eq-sides body))
        witness (when lhs (or (peel-witness lhs rhs) (peel-witness rhs lhs)))]
    (if-not witness
      ps
      (or (non-budget-nil #(basic/exact ps (build-exists-proof ps g {:type (:type ex) :pred pred :body body :witness witness})))
          ps))))

;; ── Tactic 5: close unfolded `CljM.eqF fuel 0 a a` via `<D>.eqF_refl` ───────────────────

(defn- vvec-items [t]
  (let [[h args] (e/get-app-fn-args t)]
    (when (and (= "CljM.V.vvec" (const-str h)) (= 1 (count args)))
      (loop [c (first args) acc []]
        (let [[ch cargs] (e/get-app-fn-args c)]
          (cond
            (and (= "CljM.V.vcons" (const-str ch)) (= 2 (count cargs)))
            (recur (second cargs) (conj acc (first cargs)))
            (= "CljM.V.vnil" (const-str ch)) acc
            :else nil))))))

(defn- peel-scalar-v [arg expected-head expected-ty]
  (let [[h args] (e/get-app-fn-args arg)]
    (when (and (= expected-head (const-str h)) (= 1 (count args)))
      (let [inner (first args)]
        (if (= "Nat" (str expected-ty))
          (let [[ih iargs] (e/get-app-fn-args inner)]
            (when (and (= "Int.ofNat" (const-str ih)) (= 1 (count iargs))) (first iargs)))
          inner)))))

(declare v->data-expr)

(defn- match-ctor-pattern [D-str {:keys [wenc eqf-thm]} payload {:keys [ctor fields]}]
  (when (= (count payload) (count fields))
    (let [fvals (mapv (fn [arg {:keys [head ty]}]
                        (if (= head wenc)
                          (let [sub (v->data-expr arg)] (when (= D-str (:D sub)) (:expr sub)))
                          (peel-scalar-v arg head ty)))
                      payload fields)]
      (when (every? some? fvals)
        {:D D-str :wenc wenc :eqf-thm eqf-thm
         :expr (apply e/app* (e/const' (nm ctor) []) fvals)}))))

(defn- kw-lit-tag [item]
  (let [[th targs] (e/get-app-fn-args item)]
    (when (and (= "CljM.V.vkw" (const-str th)) (= 1 (count targs)) (e/lit-str? (first targs)))
      (e/lit-str-val (first targs)))))

(defn- vvec->data-expr [t]
  (when-let [items (seq (vvec-items t))]
    (when-let [tag (kw-lit-tag (first items))]
      (let [payload (vec (rest items))]
        (some (fn [[D-str info]]
                (some #(when (= tag (:tag' %)) (match-ctor-pattern D-str info payload %))
                      (:ctor-patterns info)))
              *eqf-refl-lemmas*)))))

(defn- v->data-expr [t]
  (let [[h args] (e/get-app-fn-args t)
        hn (const-str h)]
    (or (when (= 1 (count args))
          (some (fn [[D-str {:keys [wenc eqf-thm]}]]
                  (when (= hn wenc) {:D D-str :wenc wenc :eqf-thm eqf-thm :expr (first args)}))
                *eqf-refl-lemmas*))
        (vvec->data-expr t))))

(defn- close-eqf-refl-once [ps]
  (let [g (tp/current-goal ps)
        hit (volatile! nil)]
    (walk-expr (:type g)
               (fn [t]
                 (when-not @hit
                   (let [[h args] (e/get-app-fn-args t)]
                     (when (and (= "CljM.eqF" (const-str h)) (= 4 (count args))
                                (= (nth args 2) (nth args 3)))
                       (when-let [d (v->data-expr (nth args 2))]
                         (vreset! hit (assoc d :fuel (nth args 0)))))))))
    (when-let [{:keys [wenc eqf-thm expr fuel]} @hit]
      (let [sz (e/app (e/const' (nm "CljM.size") []) (e/app (e/const' (nm wenc) []) expr))
            prop (e/app* (e/const' (nm "LT.lt") [lvl/zero]) (e/const' (nm "Nat") [])
                         (e/const' (nm "instLTNat") []) sz fuel)]
        (when-let [pf (prove-nat-bound (:env ps) g prop)]
          (non-budget-nil #(basic/rewrite ps (e/app* (e/const' (nm eqf-thm) []) expr fuel pf) false)))))))

(defn- close-eqf-refl-tactic [ps _]
  (loop [ps ps steps 0]
    (if (or (empty? (:goals ps)) (>= steps 8))
      ps
      (if-let [ps2 (close-eqf-refl-once ps)] (recur ps2 (inc steps)) ps))))

(a/register-tactic! 'clj_model_rw_fuel_ih rw-fuel-ih-tactic)
(a/register-tactic! 'clj_model_rw_eqf_ih rw-eqf-ih-tactic)
(a/register-tactic! 'clj_model_destr_ret destr-ret-tactic)
(a/register-tactic! 'clj_model_cases_data cases-data-tactic)
(a/register-tactic! 'clj_model_intro_exists intro-exists-tactic)
(a/register-tactic! 'clj_model_close_eqf_refl close-eqf-refl-tactic)
