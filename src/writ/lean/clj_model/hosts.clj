(ns writ.lean.clj-model.hosts
  "Host members (`Math/sqrt`) named in Clojure forms: which one a symbol names, and which of
   those a spec assumes signatures for a form reaches (writ.lean.clj-model.laws,
   writ.lean.clj-model.translate).")

(defn resolve-member
  "Resolve symbol `sym` in namespace `nsp` to `[fq-class-name member-name]`, or nil.
   Normal Clojure var and namespace-alias resolution runs BEFORE host resolution."
  [nsp sym]
  (when (and (symbol? sym) (namespace sym) (not (special-symbol? sym)))
    (let [ns-sym (symbol (namespace sym))
          v (try (ns-resolve nsp sym) (catch Exception _ nil))]
      (when (and (not (var? v)) (not (contains? (ns-aliases nsp) ns-sym)))
        (let [cls (try (ns-resolve nsp ns-sym) (catch Exception _ nil))]
          (when (class? cls) [(.getName ^Class cls) (name sym)]))))))

(defn referenced-keys
  "Sorted assumed host keys (`[fq-class-name member-name]`) in `host-key-set` referenced by
   `form` in `ns-sym` or any callee reachable via `find-src` (vars resolved before hosts)."
  [ns-sym form host-key-set find-src]
  (when (seq host-key-set)
    (let [found (volatile! #{}) seen (volatile! #{})]
      (letfn [(walk-form [cur-ns f]
                (let [nsp (the-ns cur-ns)]
                  (doseq [x (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) f)
                          :when (and (symbol? x) (not (special-symbol? x)))]
                    (let [v (try (ns-resolve nsp x) (catch Exception _ nil))]
                      (if (var? v)
                        (when (and (not (#{'clojure.core 'clojure.string} (ns-name (:ns (meta v)))))
                                   (not (@seen v)))
                          (vswap! seen conj v)
                          (when-let [s (find-src v)] (walk-form (:ns s) (:form s))))
                        (when-let [k (resolve-member nsp x)]
                          (when (contains? host-key-set k) (vswap! found conj k))))))))]
        (walk-form ns-sym form)
        (vec (sort @found))))))
