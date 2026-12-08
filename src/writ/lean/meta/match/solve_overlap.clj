(ns writ.lean.meta.match.solve-overlap
  "Proof of splitter precedence premises, following Lean/Meta/Match/SolveOverlap.lean.
   Uses the tactic proof state on the existing meta goal so all assignments remain
   in the match compiler's metavariable context.

   Ported from Ansatz's src/ansatz/meta/match/solve_overlap.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.meta.tactic.cases :as c]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.meta.constructions.util :as u]
            [writ.lean.meta.fvar-subst :as subst]))

;; TODO(step 3: tactics): the proof state (writ.lean.tactic.proof), term extraction
;; (writ.lean.tactic.extract), intros/exact (writ.lean.tactic.basic) and the tactic runner
;; come with the tactics. They are resolved when an overlap premise has to be proved, so the
;; match compiler loads without them; until then such a premise is an error.
(defn- tactic
  "The var `sym` of the tactic layer, or an error naming the missing step."
  [sym]
  (or (try (requiring-resolve sym) (catch Exception _ nil))
      (throw (ex-info (str "Proving a splitter overlap premise needs the tactic layer ("
                           sym " is not available yet)")
                      {:kind :match-overlap-proof-failure :missing sym}))))

(defn- free-fvar-ids [term]
  (let [ids (volatile! #{})]
    (subst/map-expr-fvars (fn [id] (vswap! ids conj id) (e/fvar id)) term)
    @ids))

(defn- constructor-contradiction [ctx ps]
  (let [goal ((tactic 'writ.lean.tactic.proof/current-goal) ps)]
    (when (= (:type goal) (u/const' "False" []))
      (some
       (fn [[id d]]
         (try
           (let [[h args] (e/get-app-fn-args (:type d))]
             (when (and (e/const? h)
                        (= (e/const-name h) (name/from-string "Eq"))
                        (= 3 (count args)))
               (c/set-lctx! ctx (:lctx goal))
               (let [term (c/mk-no-confusion ctx (:type goal)
                                             (first args) (second args) (nth args 2)
                                             (e/fvar id))]
                 ((tactic 'writ.lean.tactic.basic/exact)
                  (assoc ps :env (:env @ctx)) term))))
           (catch Exception _ nil)))
       (:lctx goal)))))

(defn solve-overlap! [ctx id]
  (c/with-goal! ctx id)
  (let [run (tactic 'writ.lean.core/run-tactic)
        allowed (set (keys (:lctx (c/goal-decl ctx id))))
        ps {:env (:env @ctx)
            :goals [id]
            :meta-mctx (c/mctx ctx)
            :next-id (inc @(:next-id @ctx))
            :root-mvar id
            :trace []
            :weight 1.0}
        ps ((tactic 'writ.lean.tactic.basic/intros) ps)
        candidate (some (fn [f]
                          (when-let [p (try (f) (catch clojure.lang.ExceptionInfo _ nil))]
                            (when ((tactic 'writ.lean.tactic.proof/solved?) p)
                              (let [term ((tactic 'writ.lean.tactic.extract/extract) p)]
                                (when (every? allowed (free-fvar-ids term))
                                  [p term])))))
                        (cons #(constructor-contradiction ctx ps)
                              (map #(fn [] (run ps %))
                                   ['(contradiction) '(omega) '(simp_all)])))]
    (when-not candidate
      (throw (ex-info "Failed to solve splitter overlap premise"
                      {:kind :match-overlap-proof-failure
                       :goal ((tactic 'writ.lean.tactic.proof/format-goals) ps)})))
    (let [[ps term] candidate]
      (reset! (:meta-mctx @ctx) (:meta-mctx ps))
      (reset! (:next-id @ctx) (max @(:next-id @ctx) (:next-id ps)))
      term)))
