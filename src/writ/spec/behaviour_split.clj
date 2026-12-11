(ns writ.spec.behaviour-split
  "Where a behaviour graph can be cut in two: a part with one entry, every
  run into it passing that step first, can be its own spec, a step of
  the outer graph named by its namespace, whose outcomes are the edges
  that leave the part.  The cuts are proposed, with the text of the
  nested spec and of the outer graph; moving the steps' code into the
  nested spec's namespace is left to whoever takes one."
  (:require [clojure.string :as str]
            [writ.spec.behaviour-graph :as bgraph]
            [writ.spec.calls :refer [reachable]]))

(defn- reach-without
  "The steps reachable from `from` along edges es that do not pass step x."
  [es from x]
  (if (= from x) #{} (reachable (remove (fn [[a _ b]] (or (= a x) (= b x))) es) from)))

(defn regions
  "Each single-entry part of e's graph of two or more steps, short of the
  whole graph: {:entry h :steps #{...}}, the steps h dominates (every
  run from the first step to them passes h).  A part with a fork or a
  join in it, or that a fork or join reaches into, is left out, since
  where its branches meet is not inside it."
  [e]
  (let [graph (:behaviour-graph e)
        steps (mapv first graph)
        first-step (first steps)
        es (bgraph/edge-list e)
        from-first (reachable es first-step)
        concurrent? (fn [s] (or (bgraph/join-step? s)
                                (some bgraph/fork? (vals (get (into {} graph) s)))))]
    (vec (for [h steps
               :let [under (reachable es h)
                     region (set (filter #(and (contains? under %)
                                               (contains? from-first %)
                                               (or (= h %) (not (contains? (reach-without es first-step h) %))))
                                         steps))]
               :when (and (< 1 (count region)) (< (count region) (count steps))
                          (not-any? concurrent? region)
                          (not (bgraph/nested? h)))]
           {:entry h :steps (filterv region steps)}))))

(defn- exit-outcome
  "The outcome of the nested spec an edge leaving the part to t is: t's
  own, for an outcome in :out, else t's name."
  [t]
  (if (keyword? t) t (keyword (name t))))

(defn cut
  "Region r of e's graph as a nested spec named new-ns: its :graph rows,
  each edge that leaves it an outcome in :out, its :out outcomes, and
  the :outer graph's rows with the part replaced by new-ns."
  [e {:keys [steps]} new-ns]
  (let [inside (set steps)
        graph (:behaviour-graph e)
        rows (for [[s edges] graph :when (contains? inside s)]
               [s (into {} (for [[o t] edges] [o (if (contains? inside t) t (exit-outcome t))]))])
        exits (distinct (for [[s edges] graph :when (contains? inside s)
                              [_ t] edges :when (not (contains? inside t))]
                          t))
        entry (first steps)
        outer (concat
                (for [[s edges] graph :when (not (contains? inside s))]
                  [s (into {} (for [[o t] edges] [o (if (= t entry) new-ns t)]))])
                [[new-ns (into {} (for [t exits] [(exit-outcome t) t]))]])]
    {:graph (vec rows) :out (mapv exit-outcome exits)
     ;; the first step of the outer graph stays first
     :outer (vec (if (contains? inside (ffirst graph))
                   (cons (last outer) (butlast outer))
                   outer))}))

(defn- rows-text [rows]
  (let [w (apply max (map (comp count str first) rows))]
    (str/join "\n" (for [[s edges] rows]
                     (str "  " s (apply str (repeat (- w (count (str s))) " ")) " "
                          (str "{" (str/join ", " (for [[o t] edges] (str (pr-str o) " " t))) "}"))))))

(defn- names-step?
  "Does form f name any of steps?"
  [f steps]
  (some (set steps) (tree-seq coll? seq f)))

(defn proposal
  "The cut of region r of spec e into a spec of new-ns: the
  steps it moves, the text of the nested spec, the outer graph's new
  text, the step laws and patterns that name a moved step (which move
  with it, or no longer hold of the outer graph), and what is left to do.
  in-shape is the shape writ infers for what reaches the part's entry,
  or nil."
  [e r new-ns in-shape]
  (let [{:keys [graph out outer]} (cut e r new-ns)
        steps (:steps r)
        forms (concat (for [{:keys [kind step all by]} (:behaviour-step-laws e)
                            :when (contains? (set steps) step)]
                        (list (symbol (name kind)) step (or by all)))
                      (for [p (:behaviour-patterns e) :when (names-step? p steps)] p)
                      (for [[s ps] (:behaviour-outcomes e) :when (contains? (set steps) s)]
                        (list 'outcomes s ps)))]
    {:entry (:entry r) :steps steps :spec new-ns :out out
     :nested (str "(ns " new-ns "-spec\n  (:require [writ.spec :refer [spec graph]]))\n\n"
                  "(spec " new-ns "\n  \"" (str/join ", " steps) ", cut from " (:target e) "'s graph.\"\n  "
                  (pr-str (cond-> {:out out} (map? in-shape) (assoc :in in-shape)))
                  ")\n\n(graph\n" (rows-text graph) ")\n")
     :outer (str "(graph\n" (rows-text outer) ")\n")
     :moves (vec forms)
     :todo (cond-> [(str "move the code of " (str/join ", " (map #(str "`" % "`") steps))
                         " into `" new-ns "`, and have " (:target e) " call its entry where it called `"
                         (:entry r) "`")]
             (not (map? in-shape))
             (conj (str "give `" new-ns "`'s spec its :in, the shape of what reaches `" (:entry r)
                        "`, which writ could not infer")))}))
