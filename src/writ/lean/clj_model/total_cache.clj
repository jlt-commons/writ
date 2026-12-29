(ns writ.lean.clj-model.total-cache
  "Sound proof-term memoization for `clj_model_total` (writ.lean.clj-model.total).
   Reuses a proved term for an identical goal type only when the transitive closure of
   free variables across both goal type and proof (following local declaration `:type`
   and `:value`/`:val`) is completely resolved, free of unassigned metavariables, and
   identical in the target local context."
  (:require [writ.lean.clj-model.total-terms :refer [fvar-ids]]
            [writ.lean.expr :as e]
            [writ.lean.meta :as meta]
            [writ.lean.tactic.proof :as tp]))

(def ^:dynamic *proved*
  "An atom of `{goal-type [[proof fv-decls] ...]}` for small reusable subgoals proved in
   one run of `clj_model_total`."
  nil)

(defn- goal [ps gid] (tp/current-goal (assoc ps :goals [gid])))

(defn- close [ps gid term] (tp/assign-mvar ps gid {:kind :exact :term term}))

(defn- decl-val [d]
  (if (contains? d :value) (:value d) (:val d)))

(defn- zonk [mctx x]
  (if (and mctx (e/has-mvar? x))
    (meta/zonk-expr mctx x)
    x))

(defn- ground? [mctx x]
  (and (some? x)
       (not (e/has-mvar? x))
       (or (nil? mctx) (meta/closed-expr? mctx x))))

(defn- dep-decls
  "Transitive closure of local declarations reachable from `roots` through declaration
   `:type` and `:value`/`:val`. Returns `{fvar-id [zonked-type zonked-val]}`, or nil when
   any referenced fvar is missing from `lctx` or any dependency contains an unassigned
   metavariable."
  [mctx lctx roots]
  (loop [todo (into [] (mapcat fvar-ids) roots)
         acc {}]
    (if-let [id (peek todo)]
      (let [todo (pop todo)]
        (if (contains? acc id)
          (recur todo acc)
          (when-let [d (get lctx id)]
            (let [dt (some->> (:type d) (zonk mctx))
                  dv (some->> (decl-val d) (zonk mctx))]
              (when (and (ground? mctx dt) (or (nil? dv) (ground? mctx dv)))
                (let [more (cond-> (fvar-ids dt) dv (into (fvar-ids dv)))]
                  (recur (into todo more) (assoc acc id [dt dv]))))))))
      acc)))

(defn- fv-matches? [mctx lctx [id [t v]]]
  (when-let [d (get lctx id)]
    (let [dt (some->> (:type d) (zonk mctx))
          dv (some->> (decl-val d) (zonk mctx))]
      (and (ground? mctx dt)
           (= t dt)
           (if (nil? v)
             (nil? dv)
             (and (ground? mctx dv) (= v dv)))))))

(defn cached-proof
  "Close gid from `*proved*` when an already-proved term of the same zonked goal type has
   every transitively referenced free variable present in gid's context with the same
   zonked type and value (and no unassigned metavariables); else nil."
  [ps gid]
  (when *proved*
    (let [mctx (:meta-mctx ps)
          {:keys [type lctx]} (goal ps gid)
          type (zonk mctx type)]
      (when (ground? mctx type)
        (some (fn [[pf fv-decls]]
                (when (every? #(fv-matches? mctx lctx %) fv-decls)
                  (close ps gid pf)))
              (get @*proved* type))))))

(defn remember-proof!
  "Save gid's proved term in `*proved*` when goal type, zonked proof, and every
   transitively referenced local declaration in gid's context are resolved and free of
   unassigned metavariables."
  [ps gid]
  (when *proved*
    (let [mctx (:meta-mctx ps)
          {:keys [type lctx]} (goal ps gid)
          type (zonk mctx type)
          entries (get @*proved* type)]
      (when (and (ground? mctx type) (< (count entries) 4))
        (let [term (zonk mctx (e/mvar gid))]
          (when (ground? mctx term)
            (when-let [fv-decls (dep-decls mctx lctx [type term])]
              (let [entry [term fv-decls]]
                (when (not-any? #(= entry %) entries)
                  (swap! *proved* update type (fnil conj []) entry))))))))))

(defn with-proof-cache
  "Close gid from `*proved*` if cached, else run `(f)` and remember the proved term."
  [ps gid f]
  (or (cached-proof ps gid)
      (when-let [ps' (f)]
        (remember-proof! ps' gid)
        ps')))
