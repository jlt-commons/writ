(ns writ.spec.check-scope
  "Caches that last as long as one check.  A search a spec's laws and its summary
  all read (a model check's state graph, a property's verdicts) is made once per
  check and kept in the check's own scope, which is dropped when the check returns,
  so a run over many specs holds no graph of a spec it has finished with.  Outside
  a check a caller gets nil and keeps its own process-wide cache.")

(def ^:dynamic *scope*
  "The running check's caches, an atom of {key atom}, or nil outside a check."
  nil)

(defn cache
  "The running check's cache named k, an atom made from init on first use, or nil
  outside a check."
  [k init]
  (when-let [s *scope*]
    (or (get @s k)
        (get (swap! s #(if (contains? % k) % (assoc % k (atom init)))) k))))

(defmacro within
  "body run in a scope of its own: the caches it makes are dropped when it returns."
  [& body]
  `(binding [*scope* (atom {})] ~@body))
