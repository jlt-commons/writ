(ns writ.spec.check-scope
  "Caches that last as long as one check.  A search a spec's laws and its summary
  all read (a model check's state graph, a property's verdicts) is made once per
  check and kept in the check's own scope, which is dropped when the check returns,
  so a run over many specs holds no graph of a spec it has finished with.  Outside
  a check a caller gets nil and keeps its own process-wide cache.  Here too is what a
  sampled run's seed is made from, which a law, a check and a stand-in each start anew.")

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

;; --- the runs sampled ---------------------------------------------------------------------------

;; what runs sampled outside a law's trials and a check count by
(def ^:private process-samples {:seed 0 :drawn (atom 0)})

(def ^:dynamic *samples*
  "What the runs sampled now draw their seeds from (sample-seed): {:seed :drawn}, :drawn an
  atom of how many were sampled so far.  A law's trials have their own (with-samples)."
  process-samples)

(defn with-samples
  "f called with the runs it samples drawn from seed, counted from none: the same runs
  whatever was sampled before, by another law or another spec."
  [seed f]
  (binding [*samples* {:seed (or seed 0) :drawn (atom 0)}] (f)))

(defn sample-seed
  "A seed for a sampled run from x: *samples*' seed, x, and how many runs were sampled
  before it, so the same input sampled again runs other choices."
  [x]
  (let [{:keys [seed drawn]} *samples*]
    (bit-and (hash [seed x (swap! drawn inc)]) 0x7fffffff)))
