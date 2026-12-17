(ns writ.spec.synthesis
  "What a check with {:synthesize true} searches for before it runs a behaviour spec's laws:
  a strengthening for each invariant that is not inductive on its own (writ.spec.updr), and
  a rank for each temporal property that has none (writ.spec.rank-search).  What a search
  finds is put in the spec the check runs, as if the spec gave it, an invariant's `:by`
  grown by it, a property's `:rank` set to it, so the check proves it by the same laws and
  the same kernel route as one the spec gives: the search proposes, the check decides.  The
  report says what was found (`:synthesized` on the invariant's or the property's summary),
  in the form the spec takes, to paste.

  Untrusted, a producer of candidates: nothing here is part of what a verdict rests on."
  (:require [writ.spec.behaviour-induction :as ind]
            [writ.spec.model-check :as model-check]
            [writ.spec.updr :as updr]))

(defn- strengthened
  "Invariant inv of spec-ns's e, with what the search for a strengthening found."
  [spec-ns e inv opts]
  (let [r (try (updr/strengthen spec-ns e inv opts)
               (catch Throwable t {:refused (str "the search failed: " (ex-message t))}))]
    (cond-> (assoc inv :synthesized (dissoc r :init-state :found-forms))
      (seq (:by r)) (update :by (fnil conj []) (:by r)))))

(defn with-found
  "Behaviour spec e of spec-ns with what the searches found: each invariant's strengthening
  (none for a spec that asks for a model check, whose reachable set proves its invariants)
  and each unranked property's rank.  opts: the check's :synthesize, true or {:frames n}."
  [spec-ns e opts]
  (let [sopts (if (map? (:synthesize opts)) (:synthesize opts) {})]
    (cond-> e
      (and (seq (ind/invariants e)) (not (model-check/declared? e)))
      (update :behaviour-invariants (fn [invs] (mapv #(strengthened spec-ns e % sopts) invs)))
      (seq (:behaviour-temporals e))
      ((requiring-resolve 'writ.spec.rank-search/with-ranks) spec-ns sopts))))
