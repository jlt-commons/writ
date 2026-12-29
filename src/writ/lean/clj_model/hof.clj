(ns writ.lean.clj-model.hof
  "Higher-order recursive callee specialization: parameter partitioning, member matching,
   and finite strongly-connected-component discovery for recursive functions that pass
   invariant function arguments (writ.lean.clj-model.translate)."
  (:require [clojure.string :as str]))

(def ^:private max-scc-nodes 32)

(defn val-params
  "An arity's value parameters: fixed parameters not in :fn-params, then :rest if any."
  [{:keys [params rest fn-params]}]
  (let [fps (or fn-params {})
        fixed (keep-indexed (fn [i p] (when-not (contains? fps i) p)) params)]
    (cond-> (vec fixed) rest (conj rest))))

(defn pack-vals
  "Pack value atoms for member `mb` (omitting fixed positions in :fn-params), using
   `rest-term` to build the variadic rest."
  [{:keys [params rest fn-params]} val-atoms rest-term]
  (let [n (- (count params) (count (or fn-params {})))]
    (cond-> (vec (take n val-atoms)) rest (conj (rest-term (drop n val-atoms))))))

(defn arity-accepts?
  "Does arity `ar` accept `n` arguments?"
  [{:keys [params rest]} n]
  (if rest (<= (count params) n) (= (count params) n)))

(defn pick-arity-index
  "The index of the arity of `arities` Clojure picks for `n` arguments: the fixed arity of
   exactly `n`, else the variadic arity `n` reaches; nil when none accepts `n`."
  [arities n]
  (or (first (keep-indexed (fn [i a] (when (and (nil? (:rest a)) (= n (count (:params a)))) i)) arities))
      (first (keep-indexed (fn [i a] (when (and (:rest a) (<= (count (:params a)) n)) i)) arities))))

(defn pick-arity
  "The arity of `arities` Clojure picks for `n` arguments (`pick-arity-index`), or nil."
  [arities n]
  (when-let [i (pick-arity-index arities n)] (nth arities i)))

(defn- fn-args-match?
  "Do evaluated arguments `acc` match member `mb`'s :fn-params (identical builders at every
   fn-argument position, and none elsewhere)?"
  [mb acc]
  (let [fn-at (into {} (keep-indexed (fn [i d] (when (:f d) [i (:f d)])) acc))
        fps (or (:fn-params mb) {})]
    (and (= (count fps) (count fn-at))
         (every? (fn [[i b]] (identical? b (get fps i))) fn-at))))

(defn match-member
  "The member in `ms` matching `acc` ([{:a atom} | {:f builder} …]): matching arity (selecting
   from `all-arities` first when provided, else `arity-accepts?`), and identical builders at
   every fn-argument position (none in a variadic rest)."
  ([ms acc] (match-member ms nil acc))
  ([ms all-arities acc]
   (let [candidates (if all-arities
                      (when-let [j (pick-arity-index all-arities (count acc))]
                        (filter #(= j (:ar-idx %)) ms))
                      (filter #(arity-accepts? % (count acc)) ms))]
     (first (filter #(fn-args-match? % acc) candidates)))))

(defn builder-ids
  "Map each distinct builder in `fn-map` ({param-idx builder}) to a dense integer id by
   `identical?`: `{:id-map {param-idx id} :builders [b0 b1 …]}`."
  [fn-map]
  (reduce (fn [{:keys [id-map builders] :as acc} [i b]]
            (if-let [id (first (keep-indexed (fn [j b0] (when (identical? b b0) j)) builders))]
              (assoc-in acc [:id-map i] id)
              {:id-map (assoc id-map i (count builders)) :builders (conj builders b)}))
          {:id-map {} :builders []} (sort-by key fn-map)))

(defn cached-src
  "Cached parsed inline source `{:self :arities :ns}` for var `v`, using `ops`."
  [{:keys [inline-source parse-fn]} cache v]
  (if (contains? @cache v)
    (get @cache v)
    (let [s (when-let [{src :form sns :ns} (inline-source v)]
              (assoc (parse-fn src) :ns sns))]
      (swap! cache assoc v s)
      s)))

(defn- target-var
  "Target sourced var for call head `h` in `wnsp` (with current `[w self]`), or nil."
  [ops cache wnsp [w self h]]
  (cond
    (= h self) w
    (symbol? h) (let [x (try (ns-resolve wnsp h) (catch Exception _ nil))]
                  (when (and (var? x) (not (str/starts-with? (str (:ns (meta x))) "clojure."))
                             (cached-src ops cache x))
                    x))))

(defn- expand-macro
  "Expand macro call `form` in `wnsp` unless it is an intercepted core macro or special form."
  [intercepted wnsp form]
  (let [h (first form)]
    (when (and (symbol? h) (not (special-symbol? h)))
      (let [v (try (ns-resolve wnsp h) (catch Exception _ nil))]
        (when (and (var? v) (:macro (meta v))
                   (not (and (= "clojure.core" (str (:ns (meta v)))) (intercepted (:name (meta v))))))
          (let [m (binding [*ns* wnsp] (macroexpand-1 form))]
            (when-not (identical? m form) m)))))))

(defn- passed-fn-ids
  "Map `{param-idx builder-id}` of arguments in `cargs` (within `nf` fixed params) that name
   a tracked fn symbol in `env`."
  [env nf cargs]
  (into {} (keep-indexed (fn [k a]
                           (when (and (< k nf) (symbol? a) (contains? env a))
                             [k (get env a)]))
                         cargs)))

(defn- record-call-edge!
  "Record `[u j' u-id-map]` in `out` if `(h cargs…)` calls a sourced var passing tracked fn
   params."
  [{:keys [ops cache wnsp w self out]} h cargs env]
  (when-let [u (and (not (contains? env h)) (target-var ops cache wnsp [w self h]))]
    (let [uas (:arities (cached-src ops cache u))]
      (when-let [j' (pick-arity-index uas (count cargs))]
        (let [u-id-map (passed-fn-ids env (count (:params (nth uas j'))) cargs)]
          (when (seq u-id-map) (vswap! out conj [u j' u-id-map])))))))

(defn- walk-let
  "Walk `(let [bindings] body…)` updating tracked fn aliases in `env`."
  [walk bindings body env]
  (let [env' (reduce (fn [e [lhs rhs]]
                       (walk rhs e)
                       (cond (and (symbol? lhs) (symbol? rhs) (contains? e rhs)) (assoc e lhs (get e rhs))
                             (symbol? lhs) (dissoc e lhs)
                             :else e))
                     env (partition 2 bindings))]
    (run! #(walk % env') body)))

(defn- walk-seq
  "Walk a non-empty list form `x` under `ctx` and tracked fn map `env`."
  [ctx walk x env]
  (let [h (first x)]
    (cond
      (= 'quote h) nil
      (and (#{'let 'let* 'clojure.core/let} h) (vector? (second x)))
      (walk-let walk (second x) (nnext x) env)
      (symbol? h)
      (if-let [m (and (not (contains? env h)) (expand-macro (:intercepted (:ops ctx)) (:wnsp ctx) x))]
        (walk m env)
        (let [cargs (vec (rest x))]
          (record-call-edge! ctx h cargs env)
          (run! #(walk % env) cargs)))
      :else (run! #(walk % env) x))))

(defn- node-succ
  "Neighbor nodes `[u j' u-id-map]` reachable from `[w j id-map]` by passing tracked fn
   params; includes a self-edge when the arity uses `recur`."
  [ops cache [w j id-map]]
  (let [{:keys [self arities ns]} (cached-src ops cache w)
        ar (nth arities j)
        ctx {:ops ops :cache cache :wnsp (the-ns ns) :w w :self self
             :out (volatile! (if ((:recurs? ops) (:body ar)) #{[w j id-map]} #{}))}
        init-env (into {} (for [[idx id] id-map] [(nth (:params ar) idx) id]))]
    (letfn [(walk [x env]
              (cond (and (seq? x) (seq x)) (walk-seq ctx walk x env)
                    (map? x) (run! #(walk % env) (mapcat identity x))
                    (coll? x) (run! #(walk % env) x)))]
      (walk (:body ar) init-env))
    @(:out ctx)))

(defn- build-edges
  "Explore reachable specialized nodes from `root` up to `max-scc-nodes`."
  [ops cache root form]
  (loop [todo (list root) seen #{} edges {}]
    (if-let [n (first todo)]
      (if (seen n)
        (recur (rest todo) seen edges)
        (do (when (>= (count seen) max-scc-nodes)
              ((:refuse! ops) :recursion form "a recursive higher-order call graph exceeding the node limit"))
            (let [ns (node-succ ops cache n)]
              (recur (into (rest todo) (remove seen ns)) (conj seen n) (assoc edges n ns)))))
      edges)))

(defn- reachable
  "BFS from initial `starts` over adjacency map `adj`."
  [starts adj]
  (loop [todo (seq starts) seen #{}]
    (if-let [n (first todo)]
      (if (seen n)
        (recur (rest todo) seen)
        (recur (into (rest todo) (remove seen (get adj n))) (conj seen n)))
      seen)))

(defn- reverse-adj
  "Reverse adjacency map of `edges` restricted to nodes in `keep-set`."
  [edges keep-set]
  (reduce (fn [r [a bs]]
            (reduce (fn [r b] (if (and (keep-set a) (keep-set b)) (update r b (fnil conj #{}) a) r)) r bs))
          {} edges))

(defn eval-mixed-args
  "Evaluate `args` in `locals` using `{:fn-form? :with-fn :with-atom}`: function forms via
   `with-fn`, values via `with-atom`, calling `(k acc)` with `{:f builder}` / `{:a atom}`."
  [{:keys [fn-form? with-fn with-atom]} locals args k]
  (letfn [(go [forms acc]
            (if (empty? forms)
              (k acc)
              (if (fn-form? locals (first forms))
                (with-fn locals (first forms) (fn [b] (go (rest forms) (conj acc {:f b}))))
                (with-atom locals (first forms) (fn [a] (go (rest forms) (conj acc {:a a})))))))]
    (go args [])))

(defn recur-handler
  "Dispatch function `(fn [locals args form] …)` for `recur` inside member `mb` that carries
   invariant :fn-params. Passes filtered value atoms directly (Jolt's `recur` rebinds the
   rest parameter directly without re-packing)."
  [{:keys [all-params refuse!] :as ops} mb call]
  (fn [locals args form]
    (when (not= (count args) (count (all-params mb)))
      (refuse! :unmodelled-form form "recur with the wrong number of arguments"))
    (eval-mixed-args ops locals args
      (fn [acc]
        (if (fn-args-match? mb acc)
          (call mb (vec (keep :a acc)))
          (refuse! :recursion form "a recursive call changing a function argument"))))))

(defn group-handler
  "Dispatch function `(fn [locals args form] …)` for calling a HOF recursive group's members
   `ms` by name or var. Selects the runtime arity from the complete declaration `all-arities`
   before checking whether that arity belongs to `ms`. When `fallback?` is true, returns nil
   for an existing arity outside `ms` so the caller can dispatch it outside the group."
  [{:keys [rest-term refuse! throws-term] :as ops} ms all-arities call fallback?]
  (fn [locals args form]
    (let [ar-idx (pick-arity-index all-arities (count args))
          in-group (when (some? ar-idx) (filterv #(= ar-idx (:ar-idx %)) ms))]
      (cond
        (nil? ar-idx)
        (eval-mixed-args ops locals args (fn [_] (throws-term)))

        (empty? in-group)
        (if fallback?
          nil
          (refuse! :recursion form "a recursive call to an arity outside the specialized group"))

        :else
        (eval-mixed-args ops locals args
          (fn [acc]
            (if-let [mb (first (filter #(fn-args-match? % acc) in-group))]
              (call mb (pack-vals mb (keep :a acc) rest-term))
              (if (some :f acc)
                (refuse! :recursion form "a recursive call changing a function argument")
                (refuse! :recursion form "a recursive call passing a non-function for a function parameter")))))))))

(defn scc-group-plan
  "Prepare `{:fns :vars :inlining :root-idx :root-vals}` for translating `scc`
   (`discover-scc`) with evaluated call arguments `acc`. Sourced members omit `:name` so
   calls resolve by Var identity (`:vars`) rather than bare lexical names."
  [ops scc acc rest-term]
  (let [{:keys [nodes root builders cache]} scc
        fns (mapv (fn [vs]
                    (let [w (ffirst vs)
                          {:keys [self arities ns]} (cached-src ops cache w)]
                      {:var w :ns ns :fuel (:fuel (meta self)) :all-arities arities
                       :arities (mapv (fn [[_ j id-map]]
                                        (assoc (nth arities j)
                                               :ar-idx j
                                               :fn-params (update-vals id-map builders)))
                                      vs)}))
                  (partition-by first nodes))
        root-idx (.indexOf ^java.util.List nodes root)
        root-ar (nth (:arities (cached-src ops cache (first root))) (second root))
        root-vals (pack-vals (assoc root-ar :fn-params (update-vals (nth root 2) builders))
                             (keep :a acc) rest-term)
        vars (:m (reduce (fn [{:keys [i m]} f]
                           (let [n (count (:arities f))]
                             {:i (+ i n)
                              :m (assoc m (:var f) {:idxs (vec (range i (+ i n)))
                                                    :arities (:all-arities f)})}))
                         {:i 0 :m {}} fns))]
    {:fns fns :vars vars :inlining (map (fn [[w j _]] [w j]) nodes)
     :root-idx root-idx :root-vals root-vals}))

(defn discover-scc
  "If `[v ar-idx fn-map]` is part of a recursive cycle (self or mutual), return `{:nodes […]
   :root root :builders […] :cache cache}` for its strongly connected component; else nil.
   `ops`: `{:inline-source :parse-fn :recurs? :intercepted :refuse!}`."
  [ops [v ar-idx fn-map] form]
  (let [cache (atom {})
        {:keys [id-map builders]} (builder-ids fn-map)
        root [v ar-idx id-map]
        edges (build-edges ops cache root form)
        fwd (reachable (get edges root) edges)]
    (when (contains? fwd root)
      (let [scc (conj (reachable [root] (reverse-adj edges fwd)) root)
            order (fn [[w j m]] [(str (:ns (meta w))) (str (:name (meta w))) j (vec (sort m))])]
        {:nodes (vec (sort-by order scc)) :root root :builders builders :cache cache}))))
