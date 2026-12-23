(ns writ.prove.symbolic.evaluate
  "Evaluating terms on symbolic values: a term's value under an env, a
  defn of the target or the spec applied to values, and the clojure.core
  fns that call back into evaluation."
  (:require [writ.prove.term :as t :refer [head]]
            [writ.prove.symbolic.value :refer [alts as-view concrete conj-f define! flat fold
                                               give-up! guarded-elems note-walk! int-of lift lift2
                                               lit-value merge-values on-path opaque-rest
                                               opaque? plain-type plus? pruned record-throw! seq-append
                                               seq-of seq-rest shape step! template throws! truth unmark marks *same*]]
            [writ.prove.symbolic.coll :refer [apply-fn from-concrete negated ordered
                                              view-agg]]
            [writ.prove.symbolic.fns :refer [handlers path-of reduced-whole]]))

(declare core* app-body ev uninterpreted-value)

(defn- keyed-step
  "For a fn value (fn [acc e] (assoc acc K V)), K the entry's key and V
  reading acc only at K: a fn of the fold's init giving the step at a key
  and its value, V run with acc the init and e that entry.  nil for any
  other fn."
  [st fv]
  (let [[_ ps body] (:term fv)
        [acc e] ps
        key-of? (fn [t] (or (= t [:call 'key e]) (= t [:call 'first e])
                            (= t [:call 'nth e [:lit 0]]) (= t [:call 'nth e [:lit 0] [:nil]])))
        reads-acc-elsewhere? (fn rd [t]
                               (cond (= t acc) true
                                     (and (vector? t) (= :call (first t)) (= 'get (second t)) (= acc (nth t 2 nil))
                                          (key-of? (nth t 3 nil)))
                                     (some rd (drop 4 t))
                                     (and (vector? t) (not= :lit (first t))) (some rd (rest t))
                                     :else false))]
    (when (and (= :fn (first (:term fv))) (= 2 (count ps))
               (vector? body) (= [:call 'assoc] (subvec body 0 2)) (= 5 (count body))
               (= acc (nth body 2)) (key-of? (nth body 3))
               (not (reads-acc-elsewhere? (nth body 4))))
      (fn [init]
        (fn [x vb]
          (ev st (merge (:env fv) {acc init e {:vec [x vb] :kind :vector}}) (nth body 4)))))))

(defn- elems
  "The seq value of an element list: {:vec values}, a seq of guarded
  elements when a part is a filtered seq, or alternatives of such; give
  up when a part's length or order is unknown."
  [st env e]
  (let [join (fn [x y]
               (lift2 st (fn [x y]
                           (cond (and (:vec x) (:vec y)) {:vec (into (:vec x) (:vec y))}
                                 ;; known elements after a vector of unknown length
                                 (and (:seqv x) (:vec y)) (seq-append x (:vec y))
                                 (and (:vec x) (empty? (:vec x)) (:seqv y)) y
                                 (and (guarded-elems x) (guarded-elems y))
                                 (ordered st (concat (guarded-elems x) (guarded-elems y)))
                                 :else (give-up! "the elements of a value of unknown length")))
                      x y))]
    (case (head e)
      :enil {:vec []}
      :econs (join {:vec [(ev st env (nth e 1))]} (elems st env (nth e 2)))
      :eapp (join (elems st env (nth e 1)) (elems st env (nth e 2)))
      :elems (lift st (fn [v]
                        (cond (:vec v) {:vec (:vec v)}
                              (:seqv v) v
                              (:nil v) {:vec []}
                              (guarded-elems v) v
                              :else (give-up! "the elements of a value of unknown length")))
                   (ev st env (second e)))
      (give-up! "an element list of unknown length"))))

(def ^:private pure-fns
  '#{sort distinct reverse sort-by str name keyword subs frequencies last butlast take drop count})

(defn- core
  "A clojure.core fn applied to values."
  [st f args]
  (if-let [v (and (contains? pure-fns f)
                  ;; a throw in an argument is a throw of the call, as
                  ;; lift makes it for the fns it handles
                  (if (some #{:bottom} args)
                    :bottom
                    (let [xs (map #(concrete st %) args)]
                    (when (not-any? #{:writ.prove.symbolic/none} xs)
                      (try (let [r (apply @(resolve (symbol "clojure.core" (name f))) xs)]
                             (from-concrete st (if (seq? r) (doall r) r)))
                           (catch Throwable _ nil))))))]
    v
    (core* st f args)))

(defn- core-not= [st _ args] {:bool [:not (truth (core st '= args))]})

(defn- core-remove [st _ [a b]] (core* st 'filter [(negated st a) b]))

(defn- get-in-or
  "(get-in m ks dflt): the default when any step is missing."
  [st m ks dflt]
  (loop [m m, ks ks, in true]
    (if (empty? ks)
      (merge-values st (define! st :bool in) m dflt)
      (let [k (first ks)]
        (recur (core* st 'get [m k]) (rest ks)
               (conj-f in (truth (lift st (fn [mm] (if (or (:map mm) (:amap mm) (:nil mm) (:set mm))
                                                     (core* st 'contains? [mm k])
                                                     (give-up! "get-in through a value that is not a map")))
                                       m))))))))

;; the paths of get-in, assoc-in, update-in: vectors of known length
(defn- core-get-in [st _ [a b c :as args]]
  (let [ks (path-of b)]
    (case (count args)
      2 (reduce (fn [m k] (core* st 'get [m k])) a ks)
      3 (get-in-or st a ks c)
      (give-up! "get-in with more than a default"))))

(defn- core-assoc-in [st _ [a b c]]
  (let [ks (path-of b)]
    (when (empty? ks) (give-up! "assoc-in with an empty path"))
    ((fn put [m [k & more]]
       (if (seq more)
         (core* st 'assoc [m k (put (core* st 'get [m k]) more)])
         (core* st 'assoc [m k c])))
     a ks)))

(defn- core-update [st _ [a b c :as args]]
  (core* st 'assoc [a b (apply-fn st c (into [(core* st 'get [a b])] (drop 3 args)))]))

(defn- core-update-in [st _ [a b c :as args]]
  (path-of b)
  (core* st 'assoc-in [a b (apply-fn st c (into [(core* st 'get-in [a b])] (drop 3 args)))]))

(defn- reduced-from
  "(reduce a b xs)."
  [st a b xs]
  (cond (:nil xs) b
        (and (plus? a) (as-view xs) (not (:vec xs)))
        {:int [:+ (int-of b) (view-agg st (as-view xs) :sum)]}
        (:vec xs) (reduce (fn [acc x] (apply-fn st a [acc x])) b (:vec xs))
        ;; a step that sets the entry's own key from what
        ;; acc holds there: a map of unknown size folded
        ;; key by key, in any order the same
        (and (or (:amap xs) (:mmap xs)) (keyed-step st a))
        (lift st (fn [init] {:mmap {:op :fold :a init :b xs :step ((keyed-step st a) init)}}) b)
        :else (give-up! "reduce over a collection of unknown order")))

(defn- core-reduce [st _ [a b c :as args]]
  (if (= 3 (count args))
    (lift st (fn [xs] (reduced-from st a b xs)) c)
    ;; with no initial value
    (lift st (fn [xs] (reduced-whole st a xs)) b)))

;; (apply + xs): the sum of xs
(defn- core-apply [st _ [a b :as args]]
  (if (and (= 2 (count args)) (plus? a))
    (lift st (fn [xs] (cond (as-view xs) {:int (view-agg st (as-view xs) :sum)}
                            (:nil xs) {:int 0}
                            :else (core* st '+ (seq-of xs))))
          b)
    (give-up! "apply of other than + to one collection")))

;; the vector forms, as the seq forms: vector? of them is not decided
;; mapv and filterv are map's and filter's elements, as a vector: read as
;; map and filter alone they were seqs, and (vector? (mapv f xs)) false
;; (writ-c7d.44)
(defn- core-mapv [st _ args] (core* st 'vec [(core* st 'map args)]))

(defn- core-filterv [st _ args] (core* st 'vec [(core* st 'filter args)]))

(defn- core-not-any? [st _ args] {:bool [:not (truth (core* st 'some args))]})

;; second is the first of the rest, next the seq of it, for a value
;; of unknown shape as for any
(defn- core-second [st _ [a]]
  (lift st (fn [x] (cond
                     (:seqv x) (core* st 'first [(seq-rest st x)])
                     (opaque? x)
                     (core* st 'first [(opaque-rest st x)])
                     :else
                     (or (second (seq-of x)) {:nil true})))
        a))

(defn- core-next [st _ [a]]
  (lift st (fn [x] (if (or (opaque? x) (:seqv x))
                     (core* st 'seq [(if (:seqv x) (seq-rest st x) (opaque-rest st x))])
                     (let [r (vec (rest (seq-of x)))] (if (seq r) {:vec r :kind :seq} {:nil true}))))
        a))

(def ^:private core-fns
  "Each clojure.core fn core* knows, by name, and its handler."
  (merge handlers
         {'not= core-not=, 'remove core-remove, 'get-in core-get-in, 'assoc-in core-assoc-in,
          'update core-update, 'update-in core-update-in, 'reduce core-reduce,
          'apply core-apply, 'mapv core-mapv, 'filterv core-filterv, 'not-any? core-not-any?,
          'second core-second, 'next core-next}))

(defn- core*
  "A clojure.core fn applied to values."
  [st f args]
  (if-let [h (get core-fns f)]
    (cond-> (h st f args)
      ;; a lookup gives the entry itself; any other fn may make a value
      ;; anew, equal to an entry but not that object (value/own-entry)
      (not (contains? '#{get get-in identity} f)) unmark)
    (give-up! (str "`" f "`"))))

(defn- folded
  "v with each integer term in it folded."
  [v]
  (cond (= :bottom v) v
        (:union v) {:union (mapv (fn [[g x]] [g (folded x)]) (:union v))}
        ;; the same object, its term folded: an entry read keeps its mark
        (contains? v :int) (with-meta {:int (fold (:int v))} (meta v))
        (:vec v) (assoc v :vec (mapv folded (:vec v)))
        :else v))

(def ^:private max-unfold-depth
  "How deep a recursive definition is unfolded before evaluation gives up."
  24)

(def ^:private max-unfolds
  "How many recursive calls one goal's evaluation may unfold in all."
  400)

(defn- sig
  "The shape of a value as far as recursion on it can make progress: its
  alternatives, a vector's length and elements, an integer literal."
  [v]
  (cond (= :bottom v) :bottom
        (:union v) [:union (set (map (comp sig second) (:union v)))]
        (:vec v) [:vec (mapv sig (:vec v))]
        (and (contains? v :int) (integer? (:int v))) [:int (:int v)]
        (:map v) [:map (count (:map v))]
        (:amap v) [:amap (count (:stores (:amap v)))]
        (:seqv v) [:seqv (count (:sfx (:seqv v)))]
        :else (shape v)))

(defn- opaque-in? [g] (boolean (some #{:opaque} (tree-seq coll? seq g))))

(defn- unknown-length-in?
  "Does shape g hold a vector or a map of unknown length?  A recursion on
  one walks down it as one on a value of unknown shape does."
  [g]
  (boolean (some #(and (vector? %) (contains? #{:seqv :amap} (first %))) (tree-seq coll? seq g))))

(defn- component-call
  "A call of a fn taken at its spec, a component's: some value of its
  return type, the same for the same arguments; it throws only where the
  arguments break its :requires, which is noted as a throw there."
  [st f vs]
  (when-let [{:keys [params term]} (get-in @st [:requires f])]
    (when-not (and term (= (count params) (count vs)))
      (give-up! (str "the :requires of `" f "`, which the prover cannot read")))
    (record-throw! st [:not (truth (ev st (zipmap params vs) term))]))
  (when-let [used (:trusted-used @st)]
    (swap! used conj f))
  (let [ret (get-in @st [:trusted-rets f])
        ts (map flat vs)
        base (if (every? some? ts)
               {:id [:call f] :args (vec (apply concat ts))}
               (or (get-in @st [:call-bases [f vs]])
                   (let [b {:id [:call f (:n (swap! st update :n inc))] :args []}]
                     (swap! st assoc-in [:call-bases [f vs]] b)
                     b)))]
    (template st base [:ret] ret (:args base))))

(defn- fits-type!
  "Rule out, on the current path, that value v is not of type ty: a Nat
  that may be negative is noted as a throw there; a value whose type the
  evaluation cannot tell gives up, as why says."
  [st v ty why]
  (let [ty (plain-type ty)
        ctypes '{Keyword :keyword String :string Char :char Symbol :symbol}]
    (cond
      (= 'Any ty) nil
      (and (= 'Nat ty) (contains? v :int)) (record-throw! st [:< (:int v) 0])
      (and (= 'Int ty) (contains? v :int)) nil
      (and (= 'Bool ty) (contains? v :bool)) nil
      (and (contains? ctypes ty) (contains? v :const) (= (ctypes ty) (:ctype v))) nil
      ;; a law variable of that very type, passed along unchanged
      (= ty (get-in @st [:typed-values v])) nil
      :else (give-up! why))))

(defn- total-call
  "The value of a call of f taken at its totality, f's law that it returns
  on every input its ann admits: some value of its return type, once each
  argument is shown to be of its parameter's type and the arguments to
  meet its :requires; where they may not, that is noted as a throw."
  [st f vs why]
  (let [ps (get-in @st [:params f])]
    (when-not (= (count ps) (count vs)) (give-up! why))
    (doseq [[v ty] (map vector vs ps)] (fits-type! st v ty why))
    (when-let [{:keys [params term]} (get-in @st [:requires f])]
      (when-not (and term (= (count params) (count vs))) (give-up! why))
      (record-throw! st [:not (truth (ev st (zipmap params vs) term))]))
    (uninterpreted-value st f vs (get-in @st [:rets f]))))

(defn- total-at?
  "May a call of f, where nothing may throw, be taken at f's totality: f
  proved total, or the fn a totality law is about, called inside its own
  body, where the call is on a smaller argument?"
  [st f]
  (case (get-in @st [:total-fns f])
    :proved true
    :self (boolean (some #(= f (first %)) (:calls @st)))
    false))

(defn- uninterpreted-value
  "Some value of f's return type ret, made of uninterpreted fns of the
  arguments' integer terms."
  [st f vs ret]
  (let [ts (map flat vs)
        base (if (every? some? ts)
               {:id [:call f] :args (vec (apply concat ts))}
               (or (get-in @st [:call-bases [f vs]])
                   (let [b {:id [:call f (:n (swap! st update :n inc))] :args []}]
                     (swap! st assoc-in [:call-bases [f vs]] b)
                     b)))]
    (template st base [:ret] ret (:args base))))

(defn- uninterpreted-call
  "The value of a call of recursive f the evaluation will not unfold: some
  value of f's return type, as Suter, Koksal and Kuncak leave a call past
  the unrolling bound uninterpreted.  Its parts are uninterpreted fns of
  the arguments' integer terms, so equal arguments give equal results;
  arguments with none give one value per distinct argument list.  Every
  value f returns is among them, so a formula valid over them holds of
  the code.  Where a throw must be ruled out, the call is taken at f's
  totality when there is one to take it at; otherwise, or when f has no
  signature to say its type, the evaluation gives up, as why says."
  [st f vs why]
  (let [ret (get-in @st [:rets f])]
    (cond
      (and ret (:total @st) (total-at? st f)) (total-call st f vs why)
      (or (nil? ret) (:total @st)) (give-up! why)
      :else (uninterpreted-value st f vs ret))))

(defn- app
  "A defn of the target or the spec applied to values: its body, run on
  them.  A recursive definition is unfolded like any other -- bounded
  unrolling: exact, since each unfolding is the code's own body -- while
  the recursion stays within max-unfold-depth and the goal within
  max-unfolds calls, which is enough when a literal drives it (a pattern
  walked down to its end); past that, the call's value is uninterpreted."
  [st f vs]
  (let [d (get-in @st [:defs-of f])]
    (if (and (or (nil? d) (:outside d)) (get-in @st [:trusted-rets f]))
      (component-call st f vs)
    (do
    (when (or (nil? d) (:outside d))
      (give-up! (str "the call of `" f "`")))
    (if (and (:recursive? d) (:total @st) (= :self (get-in @st [:total-fns f])) (total-at? st f))
      ;; inside the fn a totality law is about, its own recursive call
      ;; is taken at the law at once: unrolling it proves nothing more
      (do (swap! st update :used (fnil conj #{}) f)
          (total-call st f vs (str "the recursive call of `" f "`")))
    (if-let [why (when (:recursive? d)
                   (let [{:keys [depth unfolds calls] :or {depth 0 unfolds 0}} @st
                         g (mapv sig vs)]
                     (cond
                       (or (>= depth max-unfold-depth) (>= unfolds max-unfolds))
                       (str "the recursion of `" f "`, unfolded as far as it may be")
                       ;; a call on values of unknown shape, or of unknown length,
                       ;; that has the shape of a call around it walks into more of
                       ;; the same: it never ends.  Unfolded on, each level's
                       ;; alternatives merge into the next, and the value grows
                       ;; past any memory before max-unfolds is reached
                       (and (or (opaque-in? g) (unknown-length-in? g)) (some #{[f g]} calls))
                       (str "the recursion of `" f "` over a value of unknown shape")
                       :else (do (swap! st assoc :unfolds (inc unfolds)) nil))))]
      (do (swap! st update :used (fnil conj #{}) f)
          (uninterpreted-call st f vs why))
      (app-body st f vs d)))))))

(defn- run-once
  "The value of (thunk), run on a path of its own and kept under key k:
  what it throws on is noted once, and at each use under that use's path;
  so are the walks of records it rests on (value/walk!).  The value is the
  same wherever it is used, its evaluation depending on nothing but k."
  ([st k thunk] (run-once st k thunk nil))
  ([st k thunk around]
   (let [[r tau ws] (or (get-in @st [:memo k])
                        (let [{:keys [path throws walks]} @st
                              _ (swap! st assoc :path [] :throws [] :walks (when walks #{}))
                              [r tau ws] (try
                                           (let [r (if around (around thunk) (thunk))]
                                             [r (let [ts (:throws @st)] (if (seq ts) (into [:or false] ts) false))
                                              (sort-by pr-str (:walks @st))])
                                           ;; the body ran on a path of its own, so a
                                           ;; give-up found reachable there may not be
                                           ;; on the caller's path: the caller asks again
                                           (catch clojure.lang.ExceptionInfo e
                                             (throw (if (:writ.prove.symbolic/reachable (ex-data e))
                                                      (ex-info (ex-message e) (dissoc (ex-data e) :writ.prove.symbolic/reachable) e)
                                                      e)))
                                           ;; restored however the body ends: a give-up in
                                           ;; it must not leave the caller's path emptied
                                           (finally
                                             (swap! st assoc :path path :throws throws :walks walks)))]
                          (swap! st assoc-in [:memo k] [r tau ws])
                          [r tau ws]))]
     (record-throw! st tau)
     ;; a value that rests on a walk, reused where no walk may be noted:
     ;; outside, as the walk itself would be
     (when (seq ws)
       (when-not (:walks @st) (give-up! "the entries of a record, which may hold keys it does not name"))
       (doseq [w ws] (note-walk! st w)))
     r)))

(defn- app-body
  [st f vs d]
  (swap! st update :used (fnil conj #{}) f)
  (run-once st [f vs (marks vs) *same*] #(ev st (zipmap (:params d) vs) (:body d))
            (when (:recursive? d)
              (fn [thunk]
                (swap! st #(-> % (update :depth (fnil inc 0))
                               (update :calls conj [f (mapv sig vs)])))
                (try (thunk)
                     (finally (swap! st #(-> % (update :depth dec) (update :calls pop)))))))))

(defn- ev-if
  "The value of (if test then else) under env."
  [st env x]
  (let [c (truth (ev st env (nth x 1)))
        c (if (or (boolean? c) (symbol? c)) c (define! st :bool c))]
    (cond
      ;; a test known either way: only its branch runs, as in Clojure
      (true? c) (ev st env (nth x 2))
      (false? c) (ev st env (nth x 3))
      ;; each branch is evaluated on its own path, so a throw in it
      ;; counts only when the test takes it there
      ;; a branch that gives up where the path cannot be taken is pruned
      :else (merge-values st c
                          (on-path st c #(pruned st (fn [] (ev st env (nth x 2)))))
                          (on-path st [:not c] #(pruned st (fn [] (ev st env (nth x 3)))))))))

(defn- ev-call
  "The value of a call of a clojure.core fn under env."
  [st env x]
  (if (= 'writ.prove.term/strict (second x))
    ;; a binding runs before the body; where nothing may throw, its
    ;; throws count whether or not the body reads it
    (do (when (:total @st) (ev st env (nth x 2)))
        (ev st env (nth x 3)))
    (folded (core st (second x) (mapv #(ev st env %) (drop 2 x))))))

(defn- ev-fn
  "The fn value of fn literal x under env."
  [st env x]
  (let [[_ ps body] x
        ;; which fn it is: its code and the values it closes over
        captured (into (sorted-map) (for [v (t/vars x) :when (contains? env v)] [v (get env v)]))]
    ;; one fn on the same values is run once: a let's value is put in at each
    ;; place the binding is read, and a step's fn literal with it
    {:fn (fn [vs]
           (let [run #(ev st (merge env (zipmap ps vs)) body)]
             (try (run-once st [:fn x captured vs (marks (concat (vals captured) vs)) *same*] run)
                  ;; run on a path of its own, it may give up where the
                  ;; caller's path prunes the branch: there it runs again
                  (catch clojure.lang.ExceptionInfo e
                    (let [d (ex-data e)]
                      (if (and (:writ.prove.symbolic/outside d) (not (:writ.prove.symbolic/spent d)))
                        (run)
                        (throw e)))))))
     :term x
     :env captured}))

(defn- ev-sq
  "The value of a sequence literal under env."
  [st env x]
  (let [k (or (t/sq-kind x) (when (:vector (meta x)) :vector))]
    (lift st (fn [v] (cond (:vec v) (cond-> {:vec (:vec v)} k (assoc :kind k))
                           (:seqv v) (cond-> v k (assoc-in [:seqv :kind] k))
                           :else v))
          (elems st env (second x)))))

(defn- ev-arith
  "The value of the terms linear arithmetic and its tests are read as, or
  of a throw, under env."
  [st env x]
  (case (head x)
    :lin (folded {:int (into [:+ (second x)] (for [[a k] (nth x 2)] [:* k (int-of (ev st env a))]))})
    :le {:bool [:<= 0 (int-of (ev st env (second x)))]}
    :ieq {:bool [:= 0 (int-of (ev st env (second x)))]}
    :bottom (do (record-throw! st true) :bottom)
    (give-up! (str "the term " (pr-str (t/show x))))))

(defn- apply-value
  "Value fv applied to values vs: a vector is a fn of its indices, its nth
  there, throwing past its end; a seq or nil applied throws."
  [st fv vs]
  (if (and (= 1 (count vs)) (some (fn [[_ x]] (or (:vec x) (:seqv x))) (alts fv)))
    (lift st (fn [x] (cond (or (and (:vec x) (= :vector (:kind x))) (and (:seqv x) (= :vector (:kind (:seqv x)))))
                           (core* st 'nth [x (first vs)])
                           (or (:vec x) (:seqv x) (:nil x)) (throws!)
                           :else (apply-fn st x vs)))
          fv)
    (apply-fn st fv vs)))

(defn ev
  "The value of term x under env, symbol -> value."
  [st env x]
  (step!)
  (cond
    (symbol? x) (or (get env x) (give-up! (str "the unbound `" x "`")))
    :else
    (case (head x)
      :nil {:nil true}
      :lit (lit-value st (second x))
      :sq (ev-sq st env x)
      :if (ev-if st env x)
      :call (ev-call st env x)
      :app (let [[_ f & args] x] (app st f (mapv #(ev st env %) args)))
      :fn (ev-fn st env x)
      :cfn (let [f (second x)] {:fn (fn [vs] (folded (core st f vs))) :named x})
      :dfn (let [f (second x)] {:fn (fn [vs] (app st f vs)) :named x})
      :ap (let [[_ f & args] x]
            (apply-value st (ev st env f) (mapv #(ev st env %) args)))
      (ev-arith st env x))))
