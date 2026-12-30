(ns writ.spec.returns
  "What a fn's code can return, and which steps it calls, read from its
  source without running it.  It is writ's one reading of a behaviour
  spec's code: the steps' outcomes (writ.spec.behaviour) and the routing
  between them (writ.spec.routing) are both read from these paths.  The fn is lowered (writ.lower, through Jolt's own macroexpansion)
  and each return path followed: through if, case, let, do, loop and try,
  into the target's own fns it calls, and through a local to what it was
  bound to.  A path that throws returns nothing.

  Each path ends in one of:

    {:tag :found ...}  a tagged vector, [:found x] or (vector :found x)
    {:plain true ...}  a value that is no tagged vector: a map, a set,
                       nil, a number, a fn
    {:open why ...}    a value the code does not show: an argument, the
                       result of a call writ does not read, a tag that is
                       computed

    {:call step ...}   the result of a call of a step: the run goes on
                       there (with :steps)

  and carries :form, the returned form, :when, the tests on the way to
  it, and :in, the target's fn it is in when that is not the step.  For
  routing it also carries :closed, the returned value as a form over the
  fn's inputs (`closed`: each local replaced by what it was bound to),
  :conds, the tests on the way closed alike, and :narrow, the outcomes
  each step call on the way can still have, given those tests.

  A closed form that takes apart a collection whose shape the code
  shows is worked out, whatever the items are: (first [a b]) is a, (get
  {:at :pay} :at) is :pay, (conj [a] b) is [a b].  So a loop that holds
  its state in a binding, a map or a queue of events is followed round
  state by state, and `loop-bound` says when the states it goes through
  bound it, so it stops."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [writ.arity :as arity]
            [writ.book :as book]
            [writ.lower :as l]
            [writ.spec.surface :refer [defn-parts source-url]]))

;; --- scheduling, read away -------------------------------------------------------------
;;
;; Steps that run at once may be scheduled by futures, pmap, pcalls,
;; pvalues or core.async.  writ checks what the code does with the
;; results, not how it schedules them, so the code is read as the calls
;; it runs: (future e) as e, a deref of it as the value, pmap as map.

(defn- resolved
  "The qualified name symbol h names in namespace target: clojure.core's
  or clojure.core.async's fn, or nil."
  [target h]
  (when (symbol? h)
    (let [v (try (ns-resolve (or (find-ns target) (the-ns 'clojure.core)) h) (catch Throwable _ nil))
          q (when (var? v) (symbol v))]
      (when (and q (contains? #{"clojure.core" "clojure.core.async"} (namespace q)))
        q))))

(defn race
  "What a race of core.async's alts!!, or of futures delivering to one
  promise, reads as, (race a b ..): the value of the first of a, b, ..
  to finish, any of them.  writ follows the code
  on with each (paths)."
  [& xs]
  (first xs))

(defn first-delivered
  "What futures delivering to one promise, and a deref of it, read as,
  (first-delivered a b ..): the first of a, b, .. delivered, any of
  them (promise-race).  writ follows the code on with each (paths)."
  [& xs]
  (first xs))

(def ^:private takes
  "The fns whose call is the value it waits for."
  '#{clojure.core/deref clojure.core.async/<!! clojure.core.async/<!})

(defn- called
  "The call a thunk g makes: (fn [] e) as e, else (g)."
  [g]
  (if (and (seq? g) (contains? '#{fn fn* clojure.core/fn} (first g)) (= [] (second g)) (= 3 (count g)))
    (nth g 2)
    (list g)))

(defn- state-cell?
  "Does symbol x name, in namespace target, a global var holding an atom, ref, agent or
  volatile: state, whose deref is a read of it, not a wait for a value scheduled?"
  [target x]
  (when (and (symbol? x) (find-ns target))
    (let [v (try (ns-resolve target x) (catch Throwable _ nil))
          r (when (var? v) (try @v (catch Throwable _ nil)))]
      (or (instance? clojure.lang.Atom r) (instance? clojure.lang.Ref r)
          (instance? clojure.lang.Agent r) (instance? clojure.lang.Volatile r)))))

(defn- unscheduled-call
  "Call (h & args) read away, its args already read away as args': the
  form it reads as, or nil for a call that schedules nothing."
  [q args args' race?]
  (cond
    (contains? '#{clojure.core/future clojure.core.async/thread clojure.core.async/go} q) (apply list 'do args')
    (contains? '#{clojure.core/future-call clojure.core.async/thread-call} q) (called (first args'))
    ;; a deref with a timeout may give its default instead: not read away
    (and (contains? takes q) (= 1 (count args))) (first args')
    (and (contains? '#{clojure.core.async/alts!! clojure.core.async/alts!} q)
         (vector? (first args')) (seq (first args')))
    (if race?
      (apply list `race (map #(vector % nil) (first args')))
      ;; each channel's code is read, the first's value taken
      [(apply list 'do (concat (rest (first args')) [(ffirst args')])) nil])
    (= 'clojure.core/pmap q) (apply list 'map args')
    (= 'clojure.core/pcalls q) (apply list 'vector (map called args'))
    (= 'clojure.core/pvalues q) (apply list 'vector args')))

;; A race may also be written with a promise: futures each deliver a
;; value to it, and a deref of it takes the first delivered.  Read as a
;; race only where nothing else can happen: the promise is a let's
;; binding; every other use of it in that let is a delivery, each the
;; whole of a future (or core.async thread or go) that is a binding's
;; init or a statement of the body, or the one deref, plain, after
;; every delivery; and no name a delivered value reads is bound again
;; between its delivery and the deref.  Anything else is left as it is,
;; and the effect check refuses it.

(defn- binder-names
  "The symbols binding form b binds, destructuring included."
  [b]
  (set (filter symbol? (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) b))))

(defn- delivery
  "The value form f delivers to promise p, when f is (future (deliver p
  x)) (or core.async's thread or go) and x does not name p; else nil."
  [target p f]
  (when (and (seq? f) (= 2 (count f))
             (contains? '#{clojure.core/future clojure.core.async/thread clojure.core.async/go}
                        (resolved target (first f))))
    (let [d (second f)]
      (when (and (seq? d) (= 3 (count d)) (= 'clojure.core/deliver (resolved target (first d)))
                 (= p (second d))
                 (not-any? #(= p %) (tree-seq coll? seq (nth d 2))))
        (nth d 2)))))

(defn- uses-of
  "The forms in f that mention p: [:deref form] for (deref p), [:other x]
  for any other mention."
  [target p f]
  (letfn [(go [x]
            (cond (= p x) [[:other x]]
                  (and (seq? x) (= 'quote (first x))) []
                  (and (seq? x) (= 2 (count x)) (= p (second x))
                       (= 'clojure.core/deref (resolved target (first x))))
                  [[:deref x]]
                  (map? x) (mapcat go (mapcat identity x))
                  (coll? x) (mapcat go x)
                  :else []))]
    (go f)))

(defn- promise-binding?
  "Whether init is (promise)."
  [target init]
  (and (seq? init) (= 1 (count init)) (= 'clojure.core/promise (resolved target (first init)))))

(defn- unit-kind
  "What unit [kind b x] of a let does with promise p: [:deliver value],
  [:deref form], [:none] or [:bad]."
  [target p [kd b x]]
  (let [x (if (= :body kd) b x)
        uses (uses-of target p x)]
    (if-let [d (delivery target p x)]
      [:deliver d]
      (cond (empty? uses) [:none]
            (and (= 1 (count uses)) (= :deref (ffirst uses))) [:deref (second (first uses))]
            :else [:bad]))))

(defn- indexes-of [kind kinds] (keep-indexed (fn [i [kd]] (when (= kind kd) i)) kinds))

(defn- rebinds?
  "Whether a :bind unit among units binds a name in names."
  [units names]
  (some (fn [[kd b]] (and (= :bind kd) (some names (binder-names b)))) units))

(defn- race-read?
  "Whether the units after promise p, of kinds, are a race: deliveries,
  then one deref after them all, nothing else touching p, p not bound
  again, and nothing a delivered value reads bound again before the
  deref."
  [p units kinds]
  (let [di (indexes-of :deliver kinds)
        ri (indexes-of :deref kinds)
        r (first ri)]
    (and (seq di) (= 1 (count ri)) (not-any? #(= :bad (first %)) kinds)
         (every? #(< % r) di)
         (not (rebinds? units #{p}))
         (every? (fn [i]
                   (let [reads (set (filter symbol? (tree-seq coll? seq (second (nth kinds i)))))]
                     (not (rebinds? (subvec units (inc i) r) reads))))
                 di))))

(defn- raced-let
  "Let f rebuilt with promise p, its k-th binding, read as a race over
  units of kinds (race-read? holds)."
  [f k p units kinds race?]
  (let [pairs (partition 2 (second f))
        di (set (indexes-of :deliver kinds))
        r (first (indexes-of :deref kinds))
        xs (map #(second (nth kinds %)) (sort di))
        bound (if race? (apply list `first-delivered xs) (apply list 'do (concat (rest xs) [(first xs)])))
        deref-form (second (nth kinds r))
        unit-form (fn [i]
                    (let [[kd b x] (nth units i)]
                      (cond (contains? di i) (when (= :bind kd) [:bind b nil])
                            (= i r) (if (= :bind kd)
                                      [:bind b (walk/prewalk-replace {deref-form p} x)]
                                      [:body (walk/prewalk-replace {deref-form p} b)])
                            :else (nth units i))))
        out (keep identity (concat (map unit-form (range r)) [[:bind p bound]]
                                   (map unit-form (range r (count units)))))]
    (apply list (first f)
           (vec (concat (mapcat identity (take k pairs)) (mapcat rest (filter #(= :bind (first %)) out))))
           ;; a body statement before the deref stays in the body
           (map second (filter #(= :body (first %)) out)))))

(defn- promise-race
  "Let form f with a promise read as a race (see above): the promise's
  binding gone, each delivery's binding nil and each delivering statement
  dropped, and the promise's name bound, just before the binding or
  statement that derefs it, to (first-delivered x ..) of the values
  delivered, in order, with race?, else to (do x2 .. x1), each read and
  the first the value; nil when f is no such let."
  [target f race?]
  (when (and (seq? f) (= 'clojure.core/let (resolved target (first f))) (vector? (second f))
             (even? (count (second f))))
    (let [pairs (vec (partition 2 (second f)))]
      (first
        (for [k (range (count pairs))
              :let [[p init] (nth pairs k)]
              :when (and (symbol? p) (promise-binding? target init))
              ;; the units after it: [:bind name init] and [:body form]
              :let [units (vec (concat (for [[b i] (subvec pairs (inc k))] [:bind b i])
                                       (for [x (drop 2 f)] [:body x])))
                    kinds (mapv #(unit-kind target p %) units)]
              :when (race-read? p units kinds)]
          (raced-let f k p units kinds race?))))))

(defn unscheduled
  "Form f, of namespace target, with its scheduling read away: (future
  e) as (do e), (future-call g) as (g), (deref x) as x (but for x a var
  holding state, an atom, ref, agent or volatile), pmap as map,
  (pcalls g ..) as (vector (g) ..), (pvalues e ..) as (vector e ..),
  core.async's thread and go as do, and its <!! and <! as the value
  taken; a deref passed as a fn is identity.  alts!! over a vector of
  channels is a race: with race?, (race [a nil] ..), each of which the
  paths follow; else [(do b .. a) nil], every channel's code read and
  the first's value taken, for the static check.  Futures that deliver
  to one promise, and a deref of it, are a race too (promise-race)."
  ([target f] (unscheduled target f {}))
  ([target f {:keys [race?]}]
   (let [go (fn go [x]
              (cond
                (and (seq? x) (= 'quote (first x))) x
                (and (seq? x) (promise-race target x race?)) (go (promise-race target x race?))
                (seq? x) (let [[h & args] x
                               args' (map go args)]
                           (or (when-not (and (contains? takes (resolved target h)) (= 1 (count args))
                                              (state-cell? target (first args)))
                                 (unscheduled-call (resolved target h) args args' race?))
                               ;; a head is a call's fn, not a deref passed as one
                               (apply list (if (symbol? h) h (go h)) args')))
                (vector? x) (mapv go x)
                (map? x) (into (empty x) (map (fn [[k v]] [(go k) (go v)])) x)
                (set? x) (set (map go x))
                (and (symbol? x) (contains? takes (resolved target x))) 'identity
                :else x))]
     (go f))))

;; --- the AST back as a form, to name a path -----------------------------------------

(defn form-of
  "Lowered ast as the Clojure form it reads as."
  [ast]
  (case (:op ast)
    :ref (:name ast)
    :lit (let [v (:val ast)] (if (or (symbol? v) (seq? v)) (list 'quote v) v))
    :vec (mapv form-of (:items ast))
    :set (set (map form-of (:items ast)))
    :map (zipmap (map form-of (:keys ast)) (map form-of (:vals ast)))
    :invoke (apply list (form-of (:fn ast)) (map form-of (:args ast)))
    :if (list 'if (form-of (:test ast)) (form-of (:then ast)) (form-of (:else ast)))
    :do (apply list 'do (concat (map form-of (:stmts ast)) [(form-of (:ret ast))]))
    (:let :loop) (list (if (= :let (:op ast)) 'let 'loop)
                       (vec (mapcat (fn [[b i]] [b (form-of i)]) (:bindings ast)))
                       (form-of (:body ast)))
    :recur (apply list 'recur (map form-of (:args ast)))
    :fn (list 'fn (vec (:params ast)) (form-of (:body ast)))
    :case (list 'case (form-of (:scrut ast)) '...)
    (symbol (str "<" (name (or (:op ast) :form)) ">"))))

(defn- negate
  "The test that form is false: (not form), or form when it already is one."
  [form]
  (if (and (seq? form) (= 'not (first form)) (= 2 (count form))) (second form) (list 'not form)))

;; --- closed forms: what a value is, in terms of the fn's inputs ------------------------

(def opaque
  "What a closed form has in place of a value it cannot spell: a loop's
  own binding, a recur."
  'writ.spec.returns/opaque)

(def ^:private oversized
  "`opaque`, = to it, in place of a form past max-closed.  Unlike a value
  the code does not show, what it stands for may call a step, so a path
  that holds one is :unread (leaf)."
  (with-meta opaque {::oversized true}))

(defn- oversized? [x] (and (symbol? x) (boolean (::oversized (meta x)))))

(defn- holds-oversized?
  "Does closed form f hold a form that was past max-closed?"
  [f]
  (boolean (some oversized? (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) f))))

(declare decided)

(def ^:private foldable
  "clojure.core's fns a closed form of constants is worked out through:
  pure, total on the data they are given, and quick."
  '#{first second next rest seq nth nthnext nthrest count empty? inc dec + - * pos? neg? zero?
     = not= < > <= >= not nil? some? get contains? keyword? vector? seq? map? identity})

(defn- data-form?
  "Is f a form whose value is itself: a literal, a quoted form, or a
  vector, map or set of such?"
  [f]
  (cond (or (nil? f) (boolean? f) (number? f) (string? f) (keyword? f)) true
        (seq? f) (= 'quote (first f))
        (or (vector? f) (set? f)) (every? data-form? f)
        (map? f) (every? data-form? (mapcat identity f))
        :else false))

(defn- core-sym
  "The bare name of clojure.core's fn symbol h names, or nil."
  [h]
  (when (and (symbol? h) (contains? #{nil "clojure.core"} (namespace h)))
    (symbol (name h))))

(defn- items
  "The items of closed form f when its shape is known whatever its items
  are: a vector, a seq of one, nil, the empty list; else nil."
  [f]
  (cond (vector? f) f
        (and (seq? f) (= 'seq (core-sym (first f))) (= 2 (count f)) (vector? (second f))) (second f)
        (nil? f) []
        (= f (list 'quote ())) []
        :else nil))

(defn- as-seq
  "The closed form of a seq of items xs."
  [xs]
  (when (seq xs) (list 'clojure.core/seq (vec xs))))

(defn- literal-keys?
  "Is closed form f a map whose keys are all literals?"
  [f]
  (and (map? f) (every? #(or (keyword? %) (number? %) (string? %) (boolean? %) (nil? %)) (keys f))))

(def ^:private max-items
  "The most items a collection a loop builds is followed with, item by item."
  8)

(defn- lit-key? [k] (or (keyword? k) (number? k) (string? k)))

(defn- nth-of
  "[item i of items xs], or [d] when there is none and a default d is
  given (has-d?), else nil."
  [xs i has-d? d]
  (cond (< -1 i (count xs)) [(nth xs i)]
        has-d? [d]
        :else nil))

(def ^:private by-items
  "fn name -> (fn [items] [value]), for clojure.core's fns of one
  collection whose value its items' shape decides."
  {'seq (fn [xs] [(as-seq xs)])
   'first (fn [xs] [(first xs)])
   'second (fn [xs] [(second xs)])
   'next (fn [xs] [(as-seq (rest xs))])
   'rest (fn [xs] [(or (as-seq (rest xs)) (list 'quote ()))])
   'vec (fn [xs] [xs])
   'count (fn [xs] [(count xs)])
   'empty? (fn [xs] [(empty? xs)])})

(defn- kind-test
  "[seq?, map? or vector? of x] when x's shape decides it, else nil."
  [h x]
  (when (or (map? x) (vector? x) (and (items x) (seq? x)))
    [(case h seq? (seq? x) map? (map? x) vector? (vector? x))]))

(defn- get-in-shape
  "[(get x k d)] when collection form x's shape decides it."
  [x k n d]
  (cond (and (vector? x) (int? k)) (or (nth-of x k (= 3 n) d) [nil])
        (and (literal-keys? x) (lit-key? k)) [(get x k d)]))

(def ^:private by-args
  "fn name -> (fn [x args] [value]), for clojure.core's fns of a
  collection x and more args whose value x's shape decides."
  {'nth (fn [x [k d :as args]]
          (when (and (items x) (int? k) (<= (count args) 2)) (nth-of (items x) k (= 2 (count args)) d)))
   'get (fn [x [k d :as args]]
          (when (<= (count args) 2) (get-in-shape x k (inc (count args)) d)))
   'conj (fn [x ys]
           (when (and (vector? x) (<= (+ (count x) (count ys)) max-items)) [(into x ys)]))
   'assoc (fn [x kvs]
            (when (and (literal-keys? x) (even? (count kvs)) (every? lit-key? (take-nth 2 kvs)))
              [(apply assoc x kvs)]))})

(defn- applied
  "Closed form of fn form g applied to closed form x: a (fn [p] body)'s
  body with x for p, else (g x)."
  [g x]
  (if (and (seq? g) (= 'fn (first g)) (vector? (second g)) (= 1 (count (second g))) (= 3 (count g)))
    (walk/prewalk-replace {(first (second g)) x} (nth g 2))
    (list g x)))

(defn- mapped
  "[(map g xs)] worked out over the items of xs when its shape is known
  and they are few, as a seq (or a vector, for mapv); else nil."
  [core g xs]
  (when-let [is (items xs)]
    (when (<= (count is) max-items)
      (let [ys (mapv #(applied g %) is)]
        [(if (= 'mapv core) ys (or (as-seq ys) (list 'quote ())))]))))

(defn- shaped
  "Closed call form f worked out by the shape of a collection it is
  given, when that alone decides it, whatever the items are: (first
  [a b]) is a, (next (seq [a b])) is (seq [b]), (conj [a] b) is [a b],
  (get {:k a} :k) is a.  [v] when it is worked out to v, else nil."
  [f]
  (let [[h x & args] f
        core (core-sym h)]
    (cond
      (keyword? h) (when (and (literal-keys? x) (<= (count args) 1)) [(get x h (first args))])
      (and (contains? '#{map mapv} core) (= 1 (count args))) (mapped core x (first args))
      (seq args) (when-let [g (get by-args core)] (g x args))
      (contains? '#{seq? map? vector?} core) (kind-test core x)
      :else (when-let [g (and (items x) (get by-items core))] (g (items x))))))

(defn- folded
  "Closed call form f, worked out when it calls one of `foldable` on
  constants, (first (seq [:a :b])) is :a, or takes apart a collection
  whose shape the code shows (`shaped`).  A seq it gives is quoted."
  [f]
  (let [h (first f)]
    (if (and (symbol? h) (contains? #{nil "clojure.core"} (namespace h))
             (contains? foldable (symbol (name h)))
             (every? data-form? (rest f)))
      (let [v (try (apply @(ns-resolve 'clojure.core (symbol (name h))) (map eval (rest f)))
                   (catch Throwable _ ::no))]
        (cond (= ::no v) f
              (or (seq? v) (symbol? v)) (list 'quote v)
              :else v))
      (cond (= 'vector (core-sym h)) (vec (rest f))
            :else (if-let [[v] (shaped f)] v f)))))

(def ^:private max-closed
  "The most tree nodes a single closed form may have; past it, the form
  becomes `oversized` so shared locals or unrolled loops cannot blow up
  exponentially."
  1024)

(declare closed-bounded)

(defn- env-entry
  "An :env entry [init env src closed-delay] for a binding to init in env,
  caching its bounded closed form so repeated reads of a shared local
  never re-walk its init."
  ([init env] (env-entry init env nil))
  ([init env src]
   [init env src (delay (closed-bounded {:env env} init))]))

(defn- bind-seq
  "ctx with sequential bindings bs added to :env.  When on-bind is given,
  calls (on-bind ctx b src) after binding b so callers (such as `bind`)
  can also update :locals and track destructured names."
  ([ctx bs] (bind-seq ctx bs nil))
  ([ctx bs on-bind]
   (reduce (fn [c [b init]]
             (if (symbol? b)
               (let [src (when on-bind (:writ/source (meta b)))
                     c (assoc-in c [:env b] (env-entry init (:env c) src))]
                 (if on-bind (on-bind c b src) c))
               c))
           ctx bs)))

(defn- form-size
  "The tree node count of closed form f, stopping once it passes limit."
  [f limit]
  (let [n (atom 0)]
    (letfn [(walk [x]
              (when (<= (swap! n inc) limit)
                (cond
                  (map? x) (doseq [[k v] x :while (<= @n limit)] (walk k) (walk v))
                  (coll? x) (doseq [e x :while (<= @n limit)] (walk e)))))]
      (walk f)
      @n)))

(declare closed*)

(defn- close-ref
  [ctx ast budget]
  (if-let [[init env _ cached] (get (:env ctx) (:name ast))]
    (if cached
      (let [[v sz] @cached]
        (if (neg? (swap! budget - (dec sz))) oversized v))
      (closed* (assoc ctx :env env) init budget))
    (:name ast)))

(defn- close-coll
  [ctx items budget f]
  (let [xs (mapv #(closed* ctx % budget) items)]
    (if (neg? @budget) oversized (f xs))))

(defn- close-map
  [ctx ast budget]
  (let [ks (mapv #(closed* ctx % budget) (:keys ast))
        vs (mapv #(closed* ctx % budget) (:vals ast))]
    (if (or (neg? @budget) (some oversized? ks)) oversized (zipmap ks vs))))

(defn- close-invoke
  [ctx ast budget]
  (let [f (closed* ctx (:fn ast) budget)
        args (mapv #(closed* ctx % budget) (:args ast))]
    (if (neg? @budget) oversized (folded (apply list f args)))))

(defn- close-if
  [ctx ast budget]
  (let [t (closed* ctx (:test ast) budget)]
    (if (neg? @budget)
      oversized
      (let [d (decided t)]
        (cond (true? d) (closed* ctx (:then ast) budget)
              (false? d) (closed* ctx (:else ast) budget)
              :else (let [th (closed* ctx (:then ast) budget)
                          el (closed* ctx (:else ast) budget)]
                      (if (neg? @budget) oversized (list 'if t th el))))))))

(defn- close-fn
  [ctx ast budget]
  (let [b (closed* (update ctx :env #(apply dissoc % (:params ast))) (:body ast) budget)]
    (if (neg? @budget) oversized (list 'fn (vec (:params ast)) b))))

(defn- close-case
  [ctx ast budget]
  (let [s (closed* ctx (:scrut ast) budget)]
    (if (neg? @budget)
      oversized
      (let [cls (into [] (mapcat (fn [{:keys [test body]}] [test (closed* ctx body budget)]))
                      (:clauses ast))
            def (when (:default ast) [(closed* ctx (:default ast) budget)])]
        (if (neg? @budget) oversized (apply list 'case s (concat cls def)))))))

(defn- closed*
  [ctx ast budget]
  (if (neg? (swap! budget dec))
    oversized
    (case (:op ast)
      :ref (close-ref ctx ast budget)
      :lit (form-of ast)
      :vec (close-coll ctx (:items ast) budget identity)
      :set (close-coll ctx (:items ast) budget (fn [xs] (if (some oversized? xs) oversized (set xs))))
      :map (close-map ctx ast budget)
      :invoke (close-invoke ctx ast budget)
      :if (close-if ctx ast budget)
      :do (closed* ctx (:ret ast) budget)
      :let (closed* (bind-seq ctx (:bindings ast)) (:body ast) budget)
      :fn (close-fn ctx ast budget)
      :case (close-case ctx ast budget)
      opaque)))

(defn- closed-bounded
  "[form size] for ast in ctx, collapsing to [oversized 1] past max-closed."
  [ctx ast]
  (let [budget (atom max-closed)
        f (closed* ctx ast budget)]
    (if (neg? @budget)
      [oversized 1]
      (let [sz (form-size f (inc max-closed))]
        (if (> sz max-closed) [oversized 1] [f sz])))))

(defn closed
  "Lowered ast as a form over the inputs of the fn it is in: each local
  replaced by the closed form of what it was bound to, so a form is the
  same value wherever it is read.  A local bound to nothing the code
  shows (a param, a loop's binding not unrolled) stays itself, and a form
  that grows past max-closed nodes becomes `opaque`."
  [ctx ast]
  (first (closed-bounded ctx ast)))

(defn- core-head?
  "Is form f a call of clojure.core's fn named one of names?"
  [names f]
  (and (seq? f) (symbol? (first f))
       (contains? names (symbol (name (first f))))
       (contains? #{nil "clojure.core"} (namespace (first f)))))

(defn step-call?
  "Is closed form f a call of a step of ctx (:steps), by its bare name or
  qualified by the target?"
  [ctx f]
  (and (seq? f) (symbol? (first f))
       (contains? (:steps ctx) (symbol (name (first f))))
       (contains? #{nil (str (:target ctx))} (namespace (first f)))))

(defn step-of
  "The step closed form f, a step call, calls."
  [f]
  (symbol (name (first f))))

(defn step-calls
  "The step calls in closed form f, outermost first."
  [ctx f]
  (filter #(step-call? ctx %)
          (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) f)))

(defn item-of
  "[call i] when closed form f is item i of step call call's result:
  (nth c i), (nth c i nil), (get c i), (first c), (second c)."
  [ctx f]
  (cond
    (and (core-head? '#{nth get} f) (<= 3 (count f) 4) (int? (nth f 2)) (step-call? ctx (second f)))
    [(second f) (nth f 2)]
    (and (core-head? '#{first} f) (= 2 (count f)) (step-call? ctx (second f))) [(second f) 0]
    (and (core-head? '#{second} f) (= 2 (count f)) (step-call? ctx (second f))) [(second f) 1]))

(defn- literal? [f]
  (or (nil? f) (boolean? f) (number? f) (string? f) (keyword? f)
      (and (seq? f) (= 'quote (first f)))))

(defn- unquoted [f] (if (and (seq? f) (= 'quote (first f))) (second f) f))

;; --- what a test says of a step's outcome ----------------------------------------------

(defn narrowed
  "The outcomes step call c can still have on the path of ctx."
  [ctx c]
  (get (:narrow ctx) c (get (:outcomes ctx) (step-of c))))

(defn- tagged-as?
  "Does tag t read as outcome o: o itself, or its constructor's name?"
  [ctx o t]
  (or (= o t) (and (keyword? o) (= t ((:ctor-of ctx keyword) o)))))

(defn- plain-sym [f]
  (cond (and (symbol? f) (= "clojure.core" (namespace f))) (symbol (name f))
        (seq? f) (apply list (map plain-sym f))
        (vector? f) (mapv plain-sym f)
        :else f))

(defn- contains-opaque?
  "Does closed form f contain `opaque` anywhere?"
  [f]
  (boolean (some #(= opaque %)
                 (tree-seq coll? #(if (map? %) (mapcat identity %) (seq %)) f))))

(defn- tag-test
  "[call outcomes] when closed test c says step call call's tag is one of
  the keywords given: (= tag :k), (= :k tag), identical? and
  keyword-identical? alike; the outcomes it then has."
  [ctx c]
  (when (and (core-head? '#{= identical? keyword-identical?} c) (= 3 (count c)))
    (let [[_ a b] c
          [tag k] (if (keyword? a) [b a] [a b])
          [call i] (item-of ctx tag)]
      (when (and call (= 0 i) (keyword? k) (not (contains-opaque? call)))
        [call (set (filter #(tagged-as? ctx % k) (get (:outcomes ctx) (step-of call))))]))))

(defn- pred-test
  "[call #{o}] when closed test c is the predicate of outcome o of a step
  read by predicates, applied to that step's call."
  [ctx c]
  (when-not (contains-opaque? c)
    (let [pc (plain-sym c)]
      (first (for [call (step-calls ctx c)
                   :let [preds (get (:preds ctx) (step-of call))]
                   :when preds
                   [o p] preds
                   :when (= pc (plain-sym (p call)))]
               [call #{o}])))))

(defn decides?
  "Does closed test c decide a step call's outcome: a test of its tag, or
  one of its step's predicates?"
  [ctx c]
  (boolean (or (tag-test ctx c) (pred-test ctx c))))

(defn- narrow
  "ctx on the branch where closed test c is truthy (yes) or not, or nil
  when that leaves a step call no outcome: the branch is not taken."
  [ctx c yes]
  (if-let [[call os] (when-not (contains-opaque? c)
                       (when-let [[call :as r] (or (tag-test ctx c) (pred-test ctx c))]
                         ;; a step whose outcomes the reading is not given is not narrowed
                         (when (some? (narrowed ctx call)) r)))]
    (let [now (narrowed ctx call)
          left (if yes (set (filter os now)) (set (remove os now)))]
      (when (seq left) (assoc-in ctx [:narrow call] left)))
    ctx))

(defn- decided
  "true or false when closed test c's value is known: a literal, or = of
  two literals; else nil."
  [c]
  (cond (literal? c) (if (unquoted c) true false)
        (and (core-head? '#{=} c) (= 3 (count c)) (literal? (nth c 1)) (literal? (nth c 2)))
        (= (unquoted (nth c 1)) (unquoted (nth c 2)))
        :else nil))

;; --- following the return paths -------------------------------------------------------

(def ^:private max-calls
  "How deep a path is followed into the target's fns it calls."
  8)

(def ^:private max-unrolled
  "How many times a path enters an unrolled loop's body."
  32)

(def ^:private max-entered
  "How many times, on all paths together, loops are entered when a fn's
  loops are read round for whether their states bound them."
  4096)

(declare paths paths*)

(defn- leaf
  "A path's end at ast, m what is known of it.  A path with a form past
  max-closed, in its value or its tests, is open whatever else it is, and
  :unread: a step call in that form is one no reader of the path sees."
  [ctx ast m]
  (let [nm (when (:open m) (:as-name ctx))
        v (closed ctx ast)]
    [(merge {:form (or nm (form-of ast)) :when (:when ctx) :closed v
             :conds (:conds ctx) :narrow (:narrow ctx)}
            (when (:in ctx) {:in (:in ctx)})
            (when (seq (:names ctx)) {:names (:names ctx)})
            (when (or (:oversized ctx) (holds-oversized? v))
              (let [why "it holds a value too large to read"] {:open why :unread why}))
            m
            (when nm {:open (if (= :ref (:op ast))
                              (str "it is " nm ", a value the code is given")
                              (str "it is " nm ", taken apart from a value writ does not read"))}))]))

(defn- vec-paths
  "A returned vector: tagged when its first item is a literal keyword (on
  every path to it), plain when it is no keyword, open when it is
  computed."
  [ctx ast]
  (let [head (first (:items ast))]
    (cond
      (nil? head) (leaf ctx ast {:plain true})
      (and (= :lit (:op head)) (keyword? (:val head))) (leaf ctx ast {:tag (:val head)})
      (= :lit (:op head)) (leaf ctx ast {:plain true})
      :else (for [t (paths (assoc (dissoc ctx :when) :tag-of true) head)]
              (cond (:tag t) (first (leaf (assoc ctx :when (into (vec (:when ctx)) (:when t))) ast {:tag (:tag t)}))
                    :else (first (leaf ctx ast {:open (str "the tag is computed, "
                                                          (pr-str (form-of head)))})))))))

(defn- call-paths
  "A returned call: a vector built by `vector`, a step's call (its result
  is the path's), or a fn of the target followed into, its params bound
  to the arguments; any other call is open."
  [ctx ast]
  (let [f (:fn ast)
        nm (when (= :ref (:op f)) (:name f))
        bare (when (symbol? nm) (symbol (name nm)))
        own? (and bare (not (contains? (:locals ctx) nm)) (not (contains? (:env ctx) nm))
                  (or (nil? (namespace nm)) (= (namespace nm) (str (:target ctx)))))]
    (cond
      (contains? '#{vector clojure.core/vector} nm) (vec-paths ctx {:op :vec :items (:args ast)})
      (and own? (contains? (:steps ctx) bare)) (leaf ctx ast {:call bare})
      (and own? (contains? (:defns ctx) bare)
           (not (contains? (:seen ctx) bare))
           (< (count (:seen ctx)) max-calls))
      (let [{:keys [params body]} (get (:defns ctx) bare)
            env (:env ctx)]
        (if (= (count params) (count (:args ast)))
          (paths (assoc (dissoc ctx :as-name) :in bare :seen (conj (:seen ctx) bare) :loop nil
                        :env (zipmap params (map (fn [a] (env-entry a env)) (:args ast)))
                        :locals #{})
                 body)
          (leaf ctx ast {:open (str "it is the result of " (pr-str (form-of ast))
                                    ", a call of another arity")})))
      :else (leaf ctx ast {:open (str "it is the result of " (pr-str (form-of ast))
                                      ", a call whose result is not read")}))))

;; --- a closed form as the source reads it ----------------------------------------------
;;
;; A destructured name's closed form is what the destructuring macro
;; expands it to, (nth (reserve order) 0 nil) for the o of [o v], over its
;; fresh names.  A message shows the name instead, and the pattern it
;; comes from with what that takes apart: [:booked t], when (= o :held),
;; where [o v] is (reserve order).

(defn readable
  "Closed form f with each destructured name's closed form (names: form
  -> name) shown as the name, and a call read as another's (a nested
  spec's step for the fn that runs it, which carries :writ/called) shown
  as the code writes it."
  [names f]
  (walk/prewalk (fn [x]
                  (cond (seq? x) (get names x x)
                        (and (symbol? x) (:writ/called (meta x))) (:writ/called (meta x))
                        :else x))
                f))

(defn- add-name
  "ctx with destructured name b, of pattern src ({:pattern :whole}),
  shown by its name: its closed form in :names, mapped to the name, which
  carries {:writ/where [pattern init]} when the pattern takes apart a
  value the code shows (not a parameter's)."
  [ctx b {:keys [pattern whole]}]
  (let [k (closed ctx {:op :ref :name b})
        init (when (and whole (contains? (:env ctx) whole))
               (readable (:names ctx) (closed ctx {:op :ref :name whole})))
        nm (cond-> (symbol (name b)) init (with-meta {:writ/where [pattern init]}))]
    (if (and (seq? k) (not= 'quote (first k)) (not (contains-opaque? k)))
      (assoc-in ctx [:names k] nm)
      ctx)))

(defn- wheres
  "The patterns the names in shown forms fs come from, each as [pattern
  init], one taken apart before those whose init it names."
  [fs]
  (let [of (fn [f] (keep #(:writ/where (meta %)) (filter symbol? (tree-seq coll? seq f))))
        visit (fn visit [[seen out] w]
                (if (contains? seen w)
                  [seen out]
                  (let [[seen out] (reduce visit [(conj seen w) out] (of (second w)))]
                    [seen (conj out w)])))]
    (second (reduce visit [#{} []] (mapcat of fs)))))

(defn show-where
  "The text naming what the destructured names in shown forms fs take
  apart: \", where [o v] is (reserve order)\", or \"\"."
  [fs]
  (let [ws (wheres fs)]
    (if (seq ws)
      (str ", where " (str/join " and " (map (fn [[p i]] (str (pr-str p) " is " (pr-str i))) ws)))
      "")))

(defn bind
  "ctx with let bindings bs in scope: each name to its init, for a
  returned name to be followed.  A name a destructuring pattern binds
  (writ.lower marks it :writ/source) is kept with its pattern, and its
  closed form is added to :names, to be shown by the name (readable)."
  [ctx bs]
  (bind-seq ctx bs (fn [c b src]
                     (let [c (update c :locals disj b)]
                       (if src (add-name c b src) c)))))

(defn- unbind
  "ctx with names bound to what the code does not show: params, loop
  bindings."
  [ctx names]
  (-> ctx
      (update :env #(apply dissoc % names))
      (update :locals into names)))

(defn- shown
  "Test ast as a form, a macro's own local (if-let's temp) as what it was
  bound to."
  [ctx ast]
  (let [[init] (when (= :ref (:op ast)) (get (:env ctx) (:name ast)))]
    (if (and init (str/includes? (name (:name ast)) "__"))
      (form-of init)
      (form-of ast))))

(defn- tested
  "ctx with test t shown and its closed form c on the path."
  [ctx t c]
  (cond-> (-> ctx (update :when (fnil conj []) t) (update :conds (fnil conj []) c))
    (holds-oversized? c) (assoc :oversized true)))

(defn- assume
  "ctx on the branch where test (shown as t, closed as c) is truthy (yes)
  or falsy, or nil when no step's outcome is left for it."
  [ctx t c yes]
  (some-> (narrow ctx c yes) (tested (if yes t (negate t)) (if yes c (negate c)))))

(defn- if-paths [ctx {:keys [test then else] :as ast}]
  (if (:writ/try? ast)
    ;; a try: its body and each catch
    (concat (paths ctx then) (paths ctx else))
    (let [c (closed ctx test)
          d (decided c)]
      (if (some? d)
        (paths ctx (if d then else))
        (let [t (shown ctx test)]
          (concat (some-> (assume ctx t c true) (paths then))
                  (some-> (assume ctx t c false) (paths else))))))))

(defn- clause-keys [test] (if (seq? test) (set test) #{test}))

(defn- in-keys
  "The closed test that closed form c is one of case keys ks."
  [c ks]
  (if (= 1 (count ks)) (list '= c (first ks)) (list 'contains? ks c)))

(defn- on-clause
  "ctx on the branch of a case on closed scrut c where it is one of keys
  ks (yes) or none of them, shown as t; nil when that leaves a step call
  whose tag c is no outcome."
  [ctx c ks yes t]
  (let [[call i] (item-of ctx c)
        ctx (if (and call (= 0 i) (not (contains-opaque? call)) (some? (narrowed ctx call)))
              (let [os (set (filter (fn [o] (some #(tagged-as? ctx o %) ks)) (get (:outcomes ctx) (step-of call))))
                    now (narrowed ctx call)
                    left (if yes (set (filter os now)) (set (remove os now)))]
                (when (seq left) (assoc-in ctx [:narrow call] left)))
              ctx)]
    (some-> ctx (tested t (if yes (in-keys c ks) (negate (in-keys c ks)))))))

(defn- case-paths [ctx {:keys [scrut clauses default]}]
  (let [s (form-of scrut)
        c (closed ctx scrut)
        shown-test (fn [test] (list '= s (if (seq? test) (list 'quote test) test)))]
    (if (literal? c)
      ;; a case on a value the code fixes takes one arm
      (let [v (unquoted c)]
        (if-let [cl (first (filter #(contains? (clause-keys (:test %)) v) clauses))]
          (paths ctx (:body cl))
          (when default (paths ctx default))))
      (concat (mapcat (fn [{:keys [test body]}]
                        (some-> (on-clause ctx c (clause-keys test) true (shown-test test)) (paths body)))
                      clauses)
              (when default
                (some-> (on-clause ctx c (set (mapcat (comp clause-keys :test) clauses)) false
                                   (list 'not (list 'case s '...)))
                        (paths default)))))))

(defn- tag-of-leaf
  "A path of the first item of a returned vector: the keyword it is, or
  open."
  [ctx ast]
  (if (and (= :lit (:op ast)) (keyword? (:val ast)))
    [{:tag (:val ast) :when (:when ctx)}]
    [{:open true}]))

(defn- throw? [ast]
  (and (= :invoke (:op ast)) (contains? '#{throw clojure.core/throw} (:name (:fn ast)))))

(defn- end-paths
  "A path's end, ast, that is no branch: nothing for a throw, a tag (in
  a vector's first item) or else the value it returns."
  [ctx ast]
  (cond
    (throw? ast) []
    (:tag-of ctx) (tag-of-leaf ctx ast)
    :else (case (:op ast)
            :vec (vec-paths ctx ast)
            :invoke (call-paths ctx ast)
            :ref (leaf ctx ast {:open (str "it is " (:name ast) ", a value the code is given")})
            (leaf ctx ast {:plain true}))))

(defn- state-key
  "What closed form f, a loop binding's value, is, for telling a loop
  state seen before: a literal, an input, a vector, seq or map of such
  (up to max-items), or the step calls it comes from with the outcomes
  those have; anything else is opaque."
  [ctx f]
  (let [xs (items f)]
    (cond (= opaque f) :opaque
          (literal? f) [:lit f]
          (symbol? f) [:sym f]
          (and xs (<= (count xs) max-items)) [(if (vector? f) :vec :seq) (mapv #(state-key ctx %) xs)]
          (and (literal-keys? f) (<= (count f) max-items))
          [:map (into {} (map (fn [[k v]] [k (state-key ctx v)])) f)]
          :else (let [cs (step-calls ctx f)]
                  (if (seq cs)
                    [:calls (set (map (fn [c] [(step-of c) (narrowed ctx c)]) cs))
                     (if-let [[_ i] (item-of ctx f)] i (if (step-call? ctx f) :res :other))]
                    :opaque)))))

(defn- unrolled-key
  "What a loop's bindings, closed forms fs, are, for telling a loop state
  seen before (state-key)."
  [ctx fs]
  (mapv #(state-key ctx %) fs))

(defn- may-call-step?
  "Does lowered ast name a step of ctx, itself or in the target's fns it
  names?"
  [ctx ast]
  (let [seen (volatile! #{})]
    (letfn [(own [nm] (when (and (symbol? nm) (contains? #{nil (str (:target ctx))} (namespace nm)))
                        (symbol (name nm))))
            (walk [x]
              (if (and (map? x) (= :ref (:op x)))
                (when-let [nm (own (:name x))]
                  (or (contains? (:steps ctx) nm)
                      (when (and (contains? (:defns ctx) nm) (not (contains? @seen nm)))
                        (vswap! seen conj nm)
                        (walk (:body (get (:defns ctx) nm))))))
                (cond (map? x) (some walk (vals x))
                      (coll? x) (some walk x))))]
      (boolean (walk ast)))))

(defn- cut-leaf
  "The end of a path that is not followed round loop body any further, for
  reason why: :unread where a later round may call a step."
  [ctx body why]
  (leaf ctx body (cond-> {:open why} (may-call-step? ctx body) (assoc :unread why))))

(defn- enter-loop
  "Paths of a loop's body, its names bound (bound: name -> env-entry), in
  ctx: nothing when the loop was in this state before on the path (the
  run goes round again), open when it was entered too often."
  [ctx {:keys [names body env] :as lp} bound]
  (let [log (when-not (:in ctx) (:log ctx))
        entered (or (:entered ctx) (atom 0))
        n (swap! entered inc)]
    (if (< max-entered n)
      (do (when log (swap! log update :cut #(or % :entered)))
          (if log
            []
            (cut-leaf (assoc ctx :env (merge env bound)) body
                      (str "the loop was entered more than " max-entered " times across its branches"))))
      (let [ctx (assoc ctx :env (merge env bound))
            k [(:id lp) (unrolled-key ctx (map #(closed ctx {:op :ref :name %}) names))]]
        (cond
          (contains? (:visited ctx) k)
          (do (when log (swap! log update :revisits (fnil conj []) names))
              [])
          (<= max-unrolled (count (:visited ctx)))
          (do (when log (swap! log update :cut #(or % :depth)))
              (if log
                []
                (cut-leaf ctx body (str "the loop went round " max-unrolled " times on one path"))))
          :else (paths (-> ctx (update :visited (fnil conj #{}) k) (assoc :loop lp :entered entered)
                           (update :locals #(apply disj % names)))
                       body))))))

(defn- loop-paths [ctx ast]
  (if (:unroll ctx)
    (let [names (mapv first (:bindings ast))
          ;; a loop's bindings are bound in order, as let's
          ctx* (bind ctx (:bindings ast))
          lp {:id (gensym "loop") :names names :body (:body ast) :env (:env ctx)}]
      (enter-loop (cond-> ctx (not (:entered ctx)) (assoc :entered (atom 0)))
                  lp (select-keys (:env ctx*) names)))
    (paths (unbind ctx (map first (:bindings ast))) (:body ast))))

(defn paths
  "The return paths of lowered ast, in ctx: {:target :defns :env :locals
  :when :in :seen}, and :tag-of when ast is a returned vector's first
  item, whose paths end in its tags.  For routing, also :steps (a call of
  one is a path's end, {:call step}), :outcomes and :preds of each step
  (a test of a step call's tag or predicate narrows the outcomes it can
  have on the path, :narrow), and :unroll, to follow a loop round with
  its bindings' values.  A path that may call a step it does not show, in
  a form too large to spell or a round of a loop not followed, says why
  as :unread."
  [ctx ast]
  (case (:op ast)
    (:ref :invoke :vec :lit :map :set) (paths* ctx ast)
    (paths* (dissoc ctx :as-name) ast)))

(defn- conversion-of
  "x, when lowered ast is a map pattern's reading of x, a ref, as a map:
  (if (seq? x) <x's items as a map> x).  A law's and a step's values
  are maps there, so it is x."
  [ast]
  (let [{:keys [test else]} ast]
    (when (and (= :if (:op ast)) (= :ref (:op else))
               (= :invoke (:op test)) (= :ref (:op (:fn test)))
               (contains? '#{seq? clojure.core/seq?} (:name (:fn test)))
               (= [else] (:args test)))
      else)))

(defn- race?
  "Is lowered ast a race, (race a b ..) or (first-delivered a b ..)
  (unscheduled)?"
  [ast]
  (and (= :invoke (:op ast)) (= :ref (:op (:fn ast)))
       (contains? #{`race `first-delivered} (:name (:fn ast)))))

(defn- let-paths
  "The paths of let ast.  A binding to a race, (race a b ..), goes on
  with whichever finishes first, each in turn."
  [ctx ast]
  (if-let [k (first (keep-indexed (fn [k [_ init]] (when (race? init) k)) (:bindings ast)))]
    (let [[b init] (nth (:bindings ast) k)]
      (mapcat (fn [alt]
                ;; an alts!! alternative is [value channel]; a promise's is the value
                (paths (update ctx :when (fnil conj [])
                               (list 'finishes-first (form-of (if (= `race (:name (:fn init))) (first (:items alt)) alt))))
                       (assoc-in ast [:bindings k] [b alt])))
              (:args init)))
    (paths (bind ctx (:bindings ast)) (:body ast))))

(defn- paths*
  [ctx ast]
  (case (:op ast)
    :if (if-paths ctx ast)
    :do (paths ctx (:ret ast))
    :let (let-paths ctx ast)
    :loop (loop-paths ctx ast)
    :recur (if-let [lp (and (:unroll ctx) (:loop ctx))]
             (do (when-let [log (when-not (:in ctx) (:log ctx))]
                   (swap! log update :recurs (fnil conj []) ast))
                 (enter-loop ctx lp (zipmap (:names lp) (map (fn [a] (env-entry a (:env ctx))) (:args ast)))))
             [])
    :case (case-paths ctx ast)
    :ref (if-let [[init env src] (get (:env ctx) (:name ast))]
           (let [ctx (cond-> (assoc ctx :env env)
                       (and src (not (:as-name ctx))) (assoc :as-name (symbol (name (:name ast)))))]
             (if (and (:as-name ctx) (conversion-of init))
               (paths ctx (conversion-of init))
               (paths ctx init)))
           (end-paths ctx ast))
    (end-paths ctx ast)))

;; --- the target's fns -----------------------------------------------------------------

(defn- lower-defn
  "{:params :body} of defn form f lowered in target's namespace, or nil
  when it is not a fn of one parameter list."
  [target f]
  (let [{:keys [params body]} (defn-parts f)]
    (when (vector? params)
      (let [ast (binding [*ns* (or (find-ns target) *ns*)]
                  (l/lower (list* 'fn params body)))]
        {:params (:params ast) :body (:body ast)}))))

(defn forms-defns
  "name -> {:params :body}, lowered in target's namespace, for each defn
  among forms, whose multi-arity fns are split by arity already."
  [target forms]
  (into {} (for [f forms
                 :when (and (seq? f) (contains? '#{defn defn-} (first f)))
                 :let [d (try (lower-defn target f) (catch Throwable _ nil))]
                 :when d]
             [(second f) d])))

(defn target-defns
  "name -> {:params :body}, lowered, for each defn of target, a
  multi-arity fn's arities by their arity names."
  [target]
  (require target)
  (forms-defns target (map #(unscheduled target % {:race? true})
                          (arity/split-forms (book/read-forms (source-url target)) target))))

(defn returns-of
  "The return paths of fn form (fn [params] body), read on its own."
  [form]
  (let [ast (l/lower form)]
    (vec (paths {:locals (set (:params ast)) :defns {} :env {}} (:body ast)))))

(defn step-returns
  "The return paths of step fn step of target, or nil when the target has
  no fn of one parameter of that name.  defns, when given, are the
  target's (target-defns)."
  ([target step] (step-returns target step (target-defns target)))
  ([target step defns] (step-returns target step defns {}))
  ([target step defns opts]
   (let [nm (if (contains? defns step) step (arity/arity-name step 1))]
     (when-let [{:keys [params body]} (get defns nm)]
       (vec (paths (merge {:target target :defns defns :env {} :locals (set params) :seen #{nm}}
                          (when (:unroll opts) {:entered (atom 0)})
                          opts)
                   body))))))

(defn- loop-recurs
  "The recur nodes in ast that go back round a loop (not a fn's own
  recurs), in fns nested in it too."
  [ast in-loop?]
  (cond
    (map? ast) (case (:op ast)
                 :recur (concat (when in-loop? [ast]) (loop-recurs (:args ast) in-loop?))
                 :loop (concat (loop-recurs (map second (:bindings ast)) in-loop?)
                               (loop-recurs (:body ast) true))
                 :fn (loop-recurs (:body ast) false)
                 (mapcat #(loop-recurs % in-loop?) (vals ast)))
    (sequential? ast) (mapcat #(loop-recurs % in-loop?) ast)
    :else nil))

(defn loop-bound
  "Whether the states of fn nm's loops bound them, so each stops: read
  round with their bindings' values (as routing reads them), every path
  through every loop of nm ends without coming back to a state it was in
  before, within max-unrolled rounds, and every recur of them is on some
  path.  The states, then, are finitely many and none recurs, so the
  loop stops: its measure is the states not yet visited.  Nothing for a
  fn with no loop; {:bounded true}, or {:why msg} when its states do not
  bound it."
  [target nm defns]
  (when-let [{:keys [params body]} (get defns nm)]
    (let [rs (loop-recurs body false)]
      (when (seq rs)
        (let [log (atom {})
              _ (dorun (paths {:target target :defns defns :env {} :locals (set params) :seen #{nm}
                               :steps #{} :outcomes {} :preds {} :unroll true :log log :entered (atom 0)}
                              body))
              {:keys [revisits cut recurs]} @log
              missed (remove (fn [r] (some #(identical? r %) recurs)) rs)]
          (cond
            (seq revisits)
            {:why (str "its loop comes back to a state it was in, its bindings "
                       (pr-str (vec (first revisits))) " read as before, so its states do not bound it")}
            (= :entered cut)
            {:why (str "its loop takes more than " max-entered
                       " iterations across its branches, so its states do not bound it")}
            cut {:why (str "its loop goes round more than " max-unrolled
                           " times on one path, so its states do not bound it")}
            (seq missed)
            {:why (str "writ cannot follow its loop round to " (pr-str (form-of (first missed)))
                       ", so its states do not bound it")}
            :else {:bounded true}))))))

(defn params-of
  "The params of fn nm of target, lowered, by its one-parameter arity
  when it has several; nil when there is none."
  [defns nm]
  (:params (or (get defns nm) (get defns (arity/arity-name nm 1)))))

(defn show-path
  "A return path as text: its form, the fn it is in, and its tests."
  [{:keys [form in] tests :when}]
  (str (pr-str form)
       (when in (str " in `" in "`"))
       (when (seq tests) (str ", when " (str/join " and " (map pr-str tests))))))
