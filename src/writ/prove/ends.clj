(ns writ.prove.ends
  "Which of the prover's definitions are shown to end.

  A recursive definition, a fn's or a loop's, ends when writ's static
  rule for recursion (writ.check/ends?) says so of its source, read alone:
  each call of itself, or of a fn that calls it back, descends.  It is
  asked of every definition the prover reads, for the spec's helpers and
  the target's dependencies are checked by no other rule, and of a loop at
  whatever its bindings start at, for a goal may hold it at any.

  The rule leans on some arguments being integers, so a definition ends
  only at arguments of its :ends, a type for each parameter, Any where it
  leans on none.  It leans on every other being finite, which the prover's
  values are: a law's variable is of a type of data, and each core fn the
  return check knows (writ.prove.returns.core) makes a finite value of
  finite ones."
  (:require [writ.check :as ck]
            [writ.prove.term :as t :refer [head]]))

(defn names-in
  "The definitions term t calls or holds as a value."
  [t]
  (into #{} (comp (filter #(contains? #{:app :dfn} (head %))) (map second)) (t/subterms t)))

(defn reachable
  "The definitions of defs that a call of one of qs may come to."
  [defs qs]
  (loop [todo (vec qs), seen #{}]
    (if-let [q (peek todo)]
      (if (contains? seen q)
        (recur (pop todo) seen)
        (recur (into (pop todo) (some-> (:body (get defs q)) names-in)) (conj seen q)))
      seen)))

(defn- group-of
  "q with the definitions it comes to that come back to it; nil when it
  never comes back to itself."
  [defs q]
  (let [back? #(contains? (reachable defs (names-in (:body (get defs %)))) q)]
    (when (back? q)
      (into #{q} (filter back?) (reachable defs [q])))))

(def ^:private arithmetic '#{+ - * inc dec < <= > >= zero? pos? neg? quot rem mod min max})

(defn- counted
  "The parameters of a definition that its body does arithmetic on."
  [{:keys [params body]}]
  (into #{} (comp (filter #(and (= :call (head %))
                                (or (contains? arithmetic (second %))
                                    (and (= '= (second %)) (some t/int-lit? %)))))
                  (mapcat #(drop 2 %))
                  (filter (set params)))
        (t/subterms body)))

(defn- group-counted
  "{q #{param-index ...}} for each q in group: parameter indexes used in
  arithmetic in q's body, or passed directly to a counted parameter of
  another definition in group."
  [defs group]
  (let [init (into {} (for [q group
                            :let [d (get defs q)
                                  cs (counted d)]]
                        [q (set (keep-indexed #(when (contains? cs %2) %1) (:params d)))]))
        edges (for [q group
                    :let [pidx (zipmap (:params (get defs q)) (range))]
                    t (t/subterms (:body (get defs q)))
                    :when (and (= :app (head t)) (contains? group (second t)))
                    [j arg] (map-indexed vector (drop 2 t))
                    :let [i (get pidx arg)]
                    :when (some? i)]
                [q i (second t) j])]
    (loop [m init]
      (let [m* (reduce (fn [acc [q i to j]]
                         (if (contains? (get acc to) j) (update acc q conj i) acc))
                       m edges)]
        (if (= m* m) m (recur m*))))))

(defn- demands
  "The types to ask the rule about a definition at, the least demanding
  first: none, those its signature declares, and an integer for each
  parameter it counts with (directly or through a group callee)."
  [sigs q d count-idxs]
  (let [declared (mapv #(if (contains? '#{Nat Int} %) % 'Any) (:params (get sigs q)))
        counting (fn [ty] (vec (map-indexed (fn [i _] (if (contains? count-idxs i) ty 'Any)) (:params d))))]
    [(mapv (constantly 'Any) (:params d))
     (if (= (count declared) (count (:params d))) declared (counting 'Int))
     (counting 'Int)
     (counting 'Nat)]))

(defn- own-names
  "AST ast with each qualified name of a definition of group as the plain
  name it has in its own namespace, as the rule reads one."
  [own group ast]
  (letfn [(plain [x]
            (cond (and (map? x) (= :ref (:op x)) (symbol? (:name x)) (namespace (:name x))
                       (contains? group (get own (:name x))))
                  (assoc x :name (symbol (name (:name x))))
                  (and (map? x) (= :lit (:op x))) x
                  (map? x) (into {} (map (fn [[k v]] [k (plain v)])) x)
                  (vector? x) (mapv plain x)
                  (seq? x) (doall (map plain x))
                  :else x))]
    (plain ast)))

(defn- ends-at
  "{q types} for the definitions of group, where each is shown to end at
  arguments of its types; nil when they are not."
  [{:keys [defs own shadow sigs]} group]
  (let [gcounted (group-counted defs group)
        asked (into {} (for [q group] [q (demands sigs q (get defs q) (get gcounted q))]))
        fns-at (fn [i]
                 (for [q group
                       :let [{:keys [params body]} (:source (get defs q))]]
                   {:name (symbol (name q))
                    ;; a list, to the rule, is a finite collection
                    :params (mapv (fn [p ty] (with-meta p {:tag (if (= 'Any ty) '(List Any) ty)}))
                                  params (nth (asked q) i))
                    :body (own-names own group body)}))]
    (some (fn [i] (when (ck/ends? (fns-at i) shadow)
                    (into {} (for [q group] [q (nth (asked q) i)]))))
          (range 4))))

(defn with-ends
  "defs, as writ.prove.translate/defs-of gives them for a namespace whose
  names are own, without their :source: each recursive one shown to end
  has its :ends."
  [defs own sigs]
  (let [shadow (into #{} (remove namespace) (keys own))
        groups (into #{} (keep #(when (:body (get defs %)) (group-of defs %))) (keys defs))
        ctx {:defs defs :own own :shadow shadow :sigs sigs}
        ends (into {} (map #(ends-at ctx %)) groups)]
    (into {} (for [[q d] defs]
               [q (cond-> (dissoc d :source)
                    (contains? ends q) (assoc :ends (get ends q)))]))))
