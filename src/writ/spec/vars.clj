(ns writ.spec.vars
  "State variables of a behaviour spec: the atoms, refs and volatiles of its target that the
  spec declares with `vars`, each with a shape.  A graph's state is then the position, the
  value passed along and the values of these vars, as a TLA+ spec's state is its variables.

  At run time a law sets the vars for its body (`with-vars`) and reads them (`vars-now`);
  the kernel route reads the same forms as state passing (writ.lean.clj-model.state).")

(defn agent-var?
  "Does var v hold an agent?"
  [v]
  (and (var? v) (bound? v) (instance? clojure.lang.Agent @v)))

;; An agent's state is its value and the actions sent to it that have not run yet, as
;; {:value x :pending [[action arg ..] ..]}, each action named by its fn's var, as a
;; qualified keyword.  While a law (or a search) sets the vars, an agent var holds a fresh
;; agent with the value, and a send to it is not dispatched: it is held here, at the end of
;; its queue, until `run-next!` runs it, as the environment does (writ.spec.behaviour-run).
;; So a step's sends stay pending after it, as Clojure's do: an action runs later, on
;; another thread, in the order it was sent.

(def ^:private pending
  "var -> the actions held for the agent var while its value is set: [[action arg ..] ..]."
  (atom {}))

(def ^:private action-names
  "fn -> the qualified keyword of the var holding it, found once."
  (atom {}))

(defn action-key
  "The name of agent action f, the fn some var holds, as a qualified keyword; throws for a
  fn no var holds (a fn literal), which writ cannot name in the state.  Where several vars
  hold the one fn (`+` and `+'`), the shortest name, then the first in order, so a send's
  action is named the same whichever of them the code wrote."
  [f]
  (or (get @action-names f)
      (let [k (first (sort-by (juxt (comp count str) str)
                              (for [n (all-ns), [_ v] (ns-interns n)
                                    :when (and (bound? v) (not (:macro (meta v))) (identical? f (try @v (catch Throwable _ nil))))]
                                (keyword (str (ns-name (:ns (meta v)))) (str (:name (meta v)))))))]
        (when-not k
          (throw (ex-info "writ: an agent's action is a fn no var names, which the state cannot hold; send a named fn"
                          {:writ/agent-action f})))
        (swap! action-names assoc f k)
        k)))

(defn action-fn
  "The fn agent action k (a qualified keyword) names."
  [k]
  (deref (find-var (symbol (namespace k) (name k)))))

(defn- modelled
  "The agent var whose agent is a, while its value is set; nil for another agent."
  [a]
  (first (for [v (keys @pending) :when (identical? @v a)] v)))

(defn- held-send [orig]
  (fn [a f & args]
    (if-let [v (modelled a)]
      (do (swap! pending update v (fnil conj []) (into [(action-key f)] args)) a)
      (apply orig a f args))))

(defn- held-send-via [orig]
  (fn [ex a f & args]
    (if-let [v (modelled a)]
      (do (swap! pending update v (fnil conj []) (into [(action-key f)] args)) a)
      (apply orig ex a f args))))

(defn- no-await [orig]
  (fn [& as]
    (if (some modelled as)
      (throw (ex-info "writ: await on an agent var writ models; its actions run as the environment's moves" {}))
      (apply orig as))))

(defn- with-held-sends
  "(f) with each send to an agent var whose value is set held in its queue."
  [f]
  (let [s send so send-off sv send-via aw await]
    (with-redefs [send (held-send s) send-off (held-send so) send-via (held-send-via sv) await (no-await aw)]
      (f))))

(defn held?
  "Is agent var v's value set, so its sends are held (within with-vars*)?"
  [v]
  (contains? @pending v))

(defn state-of
  "The state var v holds now: its reference's value, or an agent's {:value :pending}."
  [v]
  (if (agent-var? v)
    {:value @@v :pending (get @pending v [])}
    @@v))

(defn set-var!
  "Set the reference var v holds to x; an agent var to x's :value, its pending actions to x's
  :pending."
  [v x]
  (let [r @v]
    (cond (instance? clojure.lang.Atom r) (reset! r x)
          (instance? clojure.lang.Volatile r) (vreset! r x)
          (instance? clojure.lang.Ref r) (dosync (ref-set r x))
          (instance? clojure.lang.Agent r) (do (alter-var-root v (constantly (agent (:value x))))
                                               (swap! pending assoc v (vec (:pending x))))
          :else (throw (ex-info (str "writ: `" (:name (meta v)) "` holds no atom, ref, volatile or agent") {:var v})))))

(defn run-next!
  "Run the first action pending at agent var v, as its agent would: on the value it holds,
  the sends it makes held after the rest; the value it gives is the agent's.  Throws when
  none is pending, or when the action throws (the agent would fail)."
  [v]
  (let [[[k & args] & more] (get @pending v)]
    (when-not k (throw (ex-info (str "writ: no action is pending at `" (:name (meta v)) "`") {:var v})))
    (swap! pending assoc v (vec more))
    (let [nv (try (with-held-sends #(apply (action-fn k) @@v args))
                  (catch Throwable t
                    (throw (ex-info (str "the action " k " of agent `" (:name (meta v)) "` threw, which fails the agent: "
                                         (ex-message t))
                                    {:writ/agent-failed v :action k}))))]
      (alter-var-root v (constantly (agent nv)))
      nv)))

(def ^:private lock (Object.))

(defn with-vars*
  "(f) with each var of vs ([[var value] ...]) set to its value, each put back as it was
  after.  An agent var's value is {:value :pending}, and while it is set the sends to it are
  held (see `pending`)."
  [vs f]
  (locking lock
    (let [old (mapv (fn [[v _]] (if (agent-var? v) [v ::agent @v (get @pending v ::none)] [v @@v])) vs)
          agents? (some (fn [[v]] (agent-var? v)) vs)]
      (try (doseq [[v x] vs] (set-var! v x))
           (if agents? (with-held-sends f) (f))
           (finally (doseq [[v x a p] old]
                      (if (= ::agent x)
                        (do (alter-var-root v (constantly a))
                            (if (= ::none p) (swap! pending dissoc v) (swap! pending assoc v p)))
                        (set-var! v x))))))))

(defn- var-sym
  "The symbol of a var as a law names it: itself, or (deref (var s)), as writ.spec.laws
  reads a private var of the target."
  [x]
  (if (and (seq? x) (= 'deref (first x)) (seq? (second x)) (= 'var (first (second x))))
    (second (second x))
    x))

(defmacro with-vars
  "body with each declared var set to a value: (with-vars [cash 10 sales 0] body)."
  [bindings & body]
  `(with-vars* ~(vec (for [[v x] (partition 2 bindings)] `[(var ~(var-sym v)) ~x])) (fn [] ~@body)))

(defmacro vars-now
  "The map of the vars' values now, each keyed by its name: (vars-now [cash sales])."
  [vs]
  (let [ks (map #(keyword (name (var-sym %))) vs)]
    (when-not (apply distinct? nil ks)
      (throw (ex-info (str "writ: vars-now of two vars of one name, which its map, keyed by name,"
                           " cannot tell apart: " (pr-str vs))
                      {:vars vs})))
    (into {} (map (fn [k v] [k `(state-of (var ~(var-sym v)))]) ks vs))))

(defn refs-of
  "The vars behaviour spec entry e declares, resolved in its target, loaded first: a spec
  namespace need not require its target, and resolved before it was, the vars were none, so
  a search ran the steps with no vars set and read none back (writ-c7d.167)."
  [e]
  (when (seq (:behaviour-vars e))
    (try (require (:target e)) (catch Throwable _ nil)))
  (vec (keep (fn [[sym]] (try (ns-resolve (the-ns (:target e)) sym) (catch Throwable _ nil)))
             (:behaviour-vars e))))

(defn values-of
  "{:name value} of the vars vs now, each keyed as vars-now keys it."
  [vs]
  (into {} (for [v vs] [(keyword (name (symbol v))) (state-of v)])))

(defn isolated
  "(f) with the vars vs put back as they were after it, and no other law's run on them
  meanwhile: a law's terms, run alone to see what they give, must not leave the program's
  state changed, nor run while another law has set it."
  [vs f]
  (if (empty? vs) (f) (with-vars* (mapv (fn [v] [v (state-of v)]) vs) f)))

;; --- the static check's reading ----------------------------------------------------------

(def ^:private ref-makers '#{atom ref volatile! agent})

(defn- op-of [f names]
  (when (and (seq? f) (symbol? (first f)) (contains? names (second f)))
    (let [h (first f)]
      (when (or (nil? (namespace h)) (= "clojure.core" (namespace h)))
        (symbol (name h))))))

(defn- var-def?
  "Is f the def of a var named in names to (atom x), (ref x), (volatile! x) or (agent x),
  with or without a docstring?"
  [names f]
  (and (seq? f) (= 'def (first f)) (contains? names (second f))
       (contains? #{3 4} (count f)) (or (= 3 (count f)) (string? (nth f 2)))
       (seq? (last f)) (= 2 (count (last f)))
       (contains? ref-makers (symbol (name (first (last f)))))))

(defn- core-head? [h nm]
  (and (symbol? h) (= nm (name h)) (contains? #{nil "clojure.core"} (namespace h))))

(defn- purified-call
  "Call g, its parts purified, with an op on a named var read as the value it gives."
  [names g]
  (let [[_ x & args] g
        one? (= 1 (count args))]
    (case (op-of g names)
      deref (if (empty? args) x g)
      (swap! vswap! alter commute) (if (seq args) (list* (first args) x (rest args)) g)
      (reset! vreset! ref-set) (if one? (first args) g)
      swap-vals! (if (seq args) [x (list* (first args) x (rest args))] g)
      reset-vals! (if one? [x (first args)] g)
      ;; a send runs nothing now: its action is held, so it reads as the forms it
      ;; evaluates, the action and its arguments, and no value
      (send send-off) (if (seq args) (list 'do (first args) (cons 'do (concat (rest args) [nil]))) g)
      (if (core-head? (first g) "dosync") (cons 'do (rest g)) g))))

(def ^:private binding-heads
  '#{let let* loop loop* for doseq dotimes when-let if-let when-some if-some binding
     with-open with-local-vars})

(def ^:private fn-heads '#{fn fn* defn defn- letfn defmacro defmethod})

(defn- syms-in [x] (filter #(and (symbol? %) (not= '& %)) (tree-seq coll? seq x)))

(defn- let-bound
  "The names a binding vector bv binds: its left-hand sides, and a for's or doseq's :let's."
  [bv]
  (concat (syms-in (take-nth 2 bv))
          (mapcat (fn [[k v]] (when (and (= :let k) (vector? v)) (syms-in (take-nth 2 v))))
                  (partition 2 1 bv))))

(defn- params-bound
  "The parameters fn form f (head h) binds: one arity's, the first vector before its body,
  or each arity's; a defmethod's after its dispatch value, which may be a vector."
  [h f]
  (let [f (if (= 'defmethod h) (drop 3 f) f)
        arity-params (fn [x] (when (and (seq? x) (vector? (first x))) (syms-in (first x))))]
    (concat (when (and (contains? '#{fn fn*} h) (symbol? (second f))) [(second f)])
            (if (some vector? f)
              (syms-in (first (filter vector? f)))
              (mapcat arity-params f)))))

(defn- shadowed
  "The names form f binds for its body, where it is a form that binds locals: a let's (and
  the like's) left-hand sides, a fn's parameters and a letfn's fn names; else none.  Their
  ops in the body are on the locals, not on the vars."
  [f]
  (when (and (seq? f) (symbol? (first f)))
    (let [h (symbol (name (first f)))]
      (set (cond
             (and (contains? binding-heads h) (vector? (second f))) (let-bound (second f))
             (= 'letfn h) (mapcat #(when (seq? %) (cons (first %) (syms-in (second %)))) (second f))
             (contains? fn-heads h) (params-bound h f))))))

(defn purified
  "Target form f as the static check reads it when the spec declares the vars named by
  `names` (simple symbols): each such var's def of (atom x), (ref x), (volatile! x) or
  (agent x) is the def of x, a read of it its value, an update the value it computes and a
  send to an agent the forms it evaluates, so the types, arities and purity of the code
  are checked over the values the vars hold.  `dosync` is its body.  Anything else done
  with a var (a validator, a watch, an await) is left
  as it is, effect code the check refuses, as is an op on a local that shadows a var's name
  (a parameter or a let's local named `cash` is not the var)."
  [names f]
  (cond
    (var-def? names f) (list 'def (second f) (purified names (second (last f))))
    (and (seq? f) (core-head? (first f) "quote")) f
    ;; a local that shadows a var's name is no var: an op on it is left as it is
    (seq (shadowed f)) (let [ns' (apply disj names (shadowed f))]
                         (purified-call ns' (apply list (map #(purified ns' %) f))))
    (seq? f) (purified-call names (apply list (map #(purified names %) f)))
    (vector? f) (mapv #(purified names %) f)
    (map? f) (into (empty f) (map (fn [[k v]] [(purified names k) (purified names v)])) f)
    (set? f) (into (empty f) (map #(purified names %)) f)
    :else f))
