(ns writ.lean.tactic.default-instance
  "Lean's default instances (Lean/Meta/Instances.lean `defaultInstanceExtension`,
   Elab/SyntheticMVars.lean `synthesizeUsingDefault`, v4.36.0). When ordinary instance
   synthesis stalls on a class problem whose type still has metavariables, a
   `@[default_instance]` of that class is unified with it: `HDiv Int ?β ?γ` takes
   `instHDiv : [Div α] → HDiv α α α`, which fixes `?β ?γ := Int`. Priorities are tried from
   the highest down, and the pending problems oldest first; the first success returns, so
   ordinary synthesis runs again before the next default is considered.

   The table is the env's `:default-instances` extension, filled from the attribute corpus
   (writ.lean.attrs).

   Ported from Ansatz's src/ansatz/tactic/default_instance.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.meta :as meta]
            [writ.lean.tactic.instance :as inst]))

(defn default-instances
  "class name string → [[instance-name-string priority] …] for `env`: its `:default-instances`
   extension (Lean `defaultInstanceExtension.getState`, filled from the attribute corpus).
   Instances the env lacks are dropped. An env without the extension has no default instances."
  [env]
  (into {}
        (keep (fn [[cls entries]]
                (let [present (filterv #(env/lookup env (name/from-string (first %))) entries)]
                  (when (seq present) [cls present]))))
        (env/get-extension env :default-instances {})))

(defn priorities
  "The distinct default-instance priorities, highest first (Lean's `PrioritySet`)."
  [table]
  (sort > (distinct (map second (mapcat val table)))))

(defn- class-name-of
  "The class head name of an instance problem `type`, as a string, or nil."
  [mctx type]
  (let [h (e/get-app-fn (meta/zonk-expr mctx type))]
    (when (e/const? h) (name/->string (e/const-name h)))))

(defn- telescope
  "Lean's `forallMetaTelescopeReducing` on `type`: a fresh metavariable per binder, declared in
   `lctx` (instance binders as synthetic instance problems). [mctx mvars binder-infos body]."
  [mctx st lctx type]
  (loop [mctx mctx t type mvars [] infos []]
    (let [t (if (e/forall? t) t (let [w (meta/whnf mctx st t)] (if (e/forall? w) w t)))]
      (if (e/forall? t)
        (let [id (swap! (:next-id st) inc)
              info (e/forall-info t)
              inst? (= :inst-implicit info)
              mctx (meta/add-expr-mvar-decl mctx id (e/forall-type t) lctx
                                            {:kind (if inst? :synthetic :natural)
                                             :inst-implicit? inst?})]
          (recur mctx (e/instantiate1 (e/forall-body t) (e/mvar id))
                 (conj mvars id) (conj infos info)))
        [mctx mvars infos t]))))

(defn try-default-instance
  "Lean `synthesizeUsingDefaultInstance`: unify the instance problem `mvar-id` with
   `instance-name` applied to fresh metavariables and assign it; then synthesize the instance's
   own instance arguments that are now determined. Returns the metacontext, or nil (nothing
   committed) when unification or a determined sub-instance fails. Sub-problems still carrying
   metavariables stay pending, as Lean's `synthesizePending` leaves them to the next round."
  [mctx st mvar-id instance-name]
  (let [env (:env st)
        decl (meta/expr-decl mctx mvar-id)
        ci (env/lookup env (name/from-string instance-name))]
    (when (and decl ci)
      (let [lctx (:lctx decl)
            st (cond-> st lctx (assoc :lctx lctx))
            lps (vec (:level-params ci))
            lids (vec (repeatedly (count lps) #(swap! (:next-id st) inc)))
            mctx (reduce meta/add-level-mvar-decl mctx lids)
            lvls (mapv lvl/mvar lids)
            ctype (cond-> (:type ci) (seq lps) (e/instantiate-level-params (zipmap lps lvls)))
            [mctx mvars infos body] (telescope mctx st lctx ctype)
            candidate (apply e/app* (e/const' (name/from-string instance-name) lvls) (map e/mvar mvars))]
        (when-let [mctx (try (meta/is-def-eq mctx st (meta/zonk-expr mctx (:type decl)) body)
                             (catch clojure.lang.ExceptionInfo _ nil))]
          (let [mctx (meta/assign-expr mctx mvar-id candidate)]
            (reduce (fn [mctx [id info]]
                      (if (not= :inst-implicit info)
                        mctx
                        (let [goal (meta/zonk-expr mctx (:type (meta/expr-decl mctx id)))]
                          (if (or (meta/has-expr-mvar? goal) (seq (meta/unassigned-level-mvars mctx goal)))
                            mctx
                            (if-let [[mctx value] (inst/synth-instance mctx st goal)]
                              (meta/assign-expr mctx id value)
                              (reduced nil))))))
                    mctx (map vector mvars infos))))))))

(defn synthesize-using-default
  "Lean `synthesizeUsingDefault`: over `pending` (instance problem ids, oldest first), for each
   priority from the highest down, apply the first default instance that succeeds.
   Returns the new metacontext, or nil when no default instance applies."
  [mctx st pending]
  (let [table (default-instances (:env st))]
    (some (fn [prio]
            (some (fn [id]
                    (when-let [cls (class-name-of mctx (:type (meta/expr-decl mctx id)))]
                      (some (fn [[instance p]]
                              (when (= p prio) (try-default-instance mctx st id instance)))
                            (get table cls))))
                  pending))
          (priorities table))))
