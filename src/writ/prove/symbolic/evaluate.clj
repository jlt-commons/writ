(ns writ.prove.symbolic.evaluate
  "Evaluating terms on symbolic values: a term's value under an env, a
  defn of the target or the spec applied to values, and the clojure.core
  fns that call back into evaluation."
  (:require [writ.prove.term :as t :refer [head]]
            [writ.prove.symbolic.state :refer [give-up! conj-all step! fresh! define! conj-f throws! record-throw!
                                               path-mark facts! off-path on-path read-pol! with-pol flip-pol
                                               pruned guarded expand-atoms path-atoms path-used! path-contradicts?
                                               flat fold intern-cached! cached-vars same-term?]]
            [writ.prove.symbolic.value :refer [lit-value alts shape *same* marks unmark merge-values lift lift2
                                               truth int-of guarded-elems note-walk! seq-of opaque-seq?
                                               check-opaque-seq! concrete opaque-rest give-up-on-nan!]]
            [writ.prove.symbolic.unbounded :refer [plain-type template max-gen seq-len seq-count seq-nth seq-rest
                                                   seq-append view-of as-view plus?]]
            [writ.prove.symbolic.vars :refer [witness-key var-value]]
            [writ.prove.symbolic.coll :refer [same-equal with-same ordered amap-lookup run-steps from-concrete
                                              apply-fn]]
            [writ.prove.symbolic.views :refer [negated view-agg]]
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
               (vector? body) (= 5 (count body)) (= [:call 'assoc] (subvec body 0 2))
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

(def ^:private order-free
  "The pure-fns that answer the same however a set was built: a set of
  known elements says nothing of the order it is walked in."
  '#{sort frequencies count})

(defn- holds-set? [x]
  (or (set? x) (and (coll? x) (boolean (some holds-set? (if (map? x) (mapcat identity x) x))))))

(defn- core
  "A clojure.core fn applied to values."
  [st f args]
  (if-let [v (and (contains? pure-fns f)
                  ;; a throw in an argument is a throw of the call, as
                  ;; lift makes it for the fns it handles
                  (if (some #{:bottom} args)
                    :bottom
                    (let [xs (map #(concrete st %) args)]
                    (when (and (not-any? #{:writ.prove.symbolic/none} xs)
                               (or (contains? order-free f) (not-any? holds-set? xs)))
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

(defn- fresh-field-val
  "A fresh symbolic value of v's shape/type under base and field key k, or nil."
  [st base k v]
  (cond
    (:amap v) (let [m (:amap v)]
                {:amap (assoc m :base {:id [(:id base) k] :args []} :stores [])})
    (:seqv v) (let [s (:seqv v)
                    b {:id [(:id base) k] :args []}]
                {:seqv {:base b :off 0 :len (seq-len st b) :sfx [] :kind (:kind s) :et (:et s)}})
    (contains? v :int) {:int (fresh! st :int)}
    (contains? v :bool) {:bool (fresh! st :bool)}
    (contains? v :const) (cond-> {:const (fresh! st :int)} (:ctype v) (assoc :ctype (:ctype v)))
    :else nil))

(defn- make-abs-record
  "A record like init, keeping unchanged fields from init and giving mutated
  fields fresh symbolic values under base; nil if any mutated field cannot
  be abstracted."
  [st {:keys [base init unchanged rest-ok?]}]
  (let [entries (for [[p k v] (:map init)]
                  (if (contains? unchanged k)
                    [p k v]
                    (when-let [fv (fresh-field-val st base k v)] [p k fv])))]
    (when (every? some? entries)
      (cond-> {:map (vec entries)}
        (:rest init) (assoc :rest (if rest-ok? (:rest init) (fresh! st :int)))
        (and rest-ok? (contains? init :none)) (assoc :none (:none init))))))

(defn- run-step-isolated
  "Run (step-fn acc e) without polluting :throws or :ground."
  [st step-fn acc e]
  (let [{:keys [throws path gen]} @st]
    (swap! st assoc :throws [] :path [] :gen (inc max-gen))
    (try (apply-fn st step-fn [acc e])
         (finally (swap! st assoc :throws throws :path path :gen gen)))))

(defn- active-entries
  "Map of key -> [guard val] for non-false entries of map value m.  A key
  that two entries may hold, each where the other does not, gives up."
  [m]
  (reduce (fn [acc [p k v]]
            (cond (false? p) acc
                  (contains? acc k) (give-up! "a fold over a record with a key set on some paths only")
                  :else (assoc acc k [p v])))
          {} (:map m)))

(defn- seqv-elem-at
  "Element of seqv xs at witness index w, accounting for :off and :sfx."
  [st xs w]
  (let [g (:gen @st 0)]
    (try (swap! st assoc :gen (inc max-gen))
         (second (seq-nth st xs w))
         (finally (swap! st assoc :gen g)))))

(defn- nonneg-from-formula [f]
  (when (and (vector? f) (= 3 (count f)))
    (let [[op a b] f]
      (cond (and (= :<= op) (integer? a) (>= a 0)) b
            (and (= :< op) (integer? a) (>= a -1)) b
            (and (= :>= op) (integer? b) (>= b 0)) a
            (and (= :> op) (integer? b) (>= b -1)) a))))

(defn- nonneg-facts [st]
  (let [{:keys [assumed defs]} @st]
    (into #{} (keep nonneg-from-formula) (concat assumed defs))))

(defn- nonneg-term? [known def-of t]
  (cond
    (integer? t) (>= t 0)
    (contains? known t) true
    (symbol? t) (if-let [d (get def-of t)] (nonneg-term? known def-of d) false)
    (not (vector? t)) false
    :else (case (first t)
            (:+ :*) (every? #(nonneg-term? known def-of %) (rest t))
            :max (boolean (some #(nonneg-term? known def-of %) (rest t)))
            :ite (and (nonneg-term? known def-of (nth t 2))
                      (nonneg-term? known def-of (nth t 3)))
            :abs true
            false)))

(defn- index-eq-guards
  "Map from unordered term pair #{a b} to guard formulas g from
  [:=> g [:= a b]] definitions in defs."
  [defs]
  (reduce (fn [m f]
            (if (and (vector? f) (= :=> (first f)) (= 3 (count f)))
              (let [g (nth f 1)
                    c (nth f 2)]
                (if (and (vector? c) (= := (first c)) (= 3 (count c)))
                  (update m #{(nth c 1) (nth c 2)} (fnil conj []) g)
                  m))
              m))
          {} defs))

(defn- conform-ctx [st]
  {:st st :nonneg (nonneg-facts st) :def-of (:def-of @st)
   :index-eqs (index-eq-guards (:defs @st)) :atoms #{}})

(defn- syntactically-false? [f]
  (or (false? f)
      (and (vector? f) (= :and (first f))
           (let [args (rest f)]
             (or (some false? args)
                 (boolean (some (fn [a] (and (vector? a) (= :not (first a))
                                             (some #(= % (second a)) args)))
                                args)))))))

(defn- conformity-expand-node [def-of out p]
  (cond
    (and (vector? p) (= :or (first p)))
    (let [live (remove #(or (syntactically-false? %) (path-contradicts? out %)) (rest p))]
      (when (= 1 (count live)) [(first live)]))
    (and (vector? p) (= :not (first p))
         (vector? (second p)) (= :not (first (second p))))
    [(second (second p))]
    (symbol? p)
    (when-let [d (get def-of p)] [d])))

(defn- expand-guard-atoms [def-of atoms g]
  (expand-atoms def-of atoms [g] conformity-expand-node))

(defn- atoms-entail?
  "Does expanded atom set `atoms` (with `def-of`) syntactically entail `g`?"
  ([def-of atoms g] (atoms-entail? def-of atoms g #{}))
  ([def-of atoms g seen]
   (cond
     (true? g) true
     (contains? atoms g) true
     (contains? seen g) false
     (and (vector? g) (= :and (first g)))
     (every? #(atoms-entail? def-of atoms % seen) (rest g))
     (and (vector? g) (= :or (first g)))
     (boolean (some #(atoms-entail? def-of atoms % seen) (rest g)))
     (symbol? g)
     (if-let [d (get def-of g)]
       (atoms-entail? def-of atoms d (conj seen g))
       false)
     :else false)))

(defn- with-guard [ctx g]
  (if (true? g)
    ctx
    (update ctx :atoms #(expand-guard-atoms (:def-of ctx) % g))))

(defn- reachable-alts [ctx v]
  (filterv (fn [[g _]] (not (path-contradicts? (:atoms ctx) g))) (alts v)))

(declare val-conforms?)

(defn- index-entry-ok? [ctx ik k-alt r]
  (when-let [[p iv] (and (:map r) (get (active-entries r) ik))]
    (and (true? p)
         (or (= iv k-alt)
             (let [sk-term (or (:int k-alt) (:const k-alt))
                   iv-term (or (:int iv) (:const iv))]
               (and sk-term iv-term
                    (boolean (some #(atoms-entail? (:def-of ctx) (:atoms ctx) %)
                                   (get (:index-eqs ctx) #{iv-term sk-term})))))))))

(defn- index-val-ok? [ctx idx sk sv]
  (let [ik (lit-value (:st ctx) idx)
        ks (reachable-alts ctx sk)]
    (and (seq ks)
         (every? (fn [[kg k-alt]]
                   (let [ctx' (with-guard ctx kg)
                         rs (reachable-alts ctx' sv)]
                     (and (seq rs)
                          (every? (fn [[rg r]]
                                    (index-entry-ok? (with-guard ctx' rg) ik k-alt r))
                                  rs))))
                 ks))))

(defn- amap-stores-conform? [ctx m]
  (every? (fn [[sg sk sp sv]]
            (or (false? sp)
                (path-contradicts? (:atoms ctx) sg)
                (let [ctx' (with-guard ctx sg)]
                  (and (val-conforms? ctx' sk (:kt m))
                       (val-conforms? ctx' sv (:vt m))
                       (or (nil? (:index m)) (index-val-ok? ctx' (:index m) sk sv))))))
          (:stores m)))

(defn- record-val-conforms? [ctx a ty]
  (when (:map a)
    (let [mes (active-entries a)]
      (every? (fn [[rk rt]]
                (let [opt? (and (seq? rt) (= 'Opt (first (plain-type rt))))
                      entry (get mes (lit-value (:st ctx) rk))]
                  (if opt?
                    (or (nil? entry) (val-conforms? ctx (second entry) rt))
                    (and entry (true? (first entry)) (val-conforms? ctx (second entry) rt)))))
              ty))))

(defn- seqv-write-in-slice?
  "Can write at base index wk fall within slice [off, off + len)?"
  [off len wk]
  (let [off (fold off) len (fold len) wk (fold wk) end (fold [:+ off len])]
    (and (not (and (integer? len) (<= len 0)))
         (not (and (integer? off) (integer? wk) (< wk off)))
         (not (and (integer? end) (integer? wk) (<= end wk))))))

(defn- seqv-writes-conform? [ctx s et]
  (let [{:keys [off len writes]} s]
    (every? (fn [[wg wk wv]]
              (or (path-contradicts? (:atoms ctx) wg)
                  (not (seqv-write-in-slice? off len wk))
                  (let [ctx' (with-guard ctx wg)
                        sg [:and [:<= off wk] [:< wk (fold [:+ off len])]]]
                    (or (path-contradicts? (:atoms ctx') sg)
                        (val-conforms? (with-guard ctx' sg) wv et)))))
            writes)))

(defn- seq-type-conforms? [ctx a pt]
  (case (first pt)
    Opt (or (:nil a) (val-conforms? ctx a (second pt)))
    Tuple (and (:vec a) (= (count (:vec a)) (count (rest pt)))
               (every? identity (map #(val-conforms? ctx %1 %2) (:vec a) (rest pt))))
    Vec (let [et (second pt)]
          (or (and (:seqv a) (= :vector (:kind (:seqv a)))
                   (= (plain-type (:et (:seqv a))) (plain-type et))
                   (every? #(val-conforms? ctx % et) (:sfx (:seqv a)))
                   (seqv-writes-conform? ctx (:seqv a) et))
              (and (:vec a) (= :vector (:kind a))
                   (every? #(val-conforms? ctx % et) (:vec a)))))
    Map (and (:amap a)
             (= (plain-type (:kt (:amap a))) (plain-type (nth pt 1)))
             (= (plain-type (:vt (:amap a))) (plain-type (nth pt 2)))
             (nil? (:index (:amap a)))
             (amap-stores-conform? ctx (:amap a)))
    Or (boolean (some #(= a (lit-value (:st ctx) %)) (rest pt)))
    false))

(defn- any-val-conforms? [a]
  (boolean (or (contains? a :int) (contains? a :const) (contains? a :bool) (:nil a) (contains? a :opaque)
               (:vec a) (:map a) (:set a) (:amap a) (:seqv a) (:mmap a))))

(defn- data-val-conforms? [ctx a pt]
  (let [d (get (:tenv @(:st ctx)) pt)]
    (when (and (seq (:ctors d)) (empty? (:params d)) (:vec a) (= :vector (:kind a)) (seq (:vec a)))
      (let [[tag & fields] (:vec a)]
        (when (and (= :keyword (:ctype tag)) (integer? (:const tag)))
          (boolean
            (some (fn [[c info]]
                    (and (= tag (lit-value (:st ctx) (keyword (str c))))
                         (= (count fields) (count (:fields info)))
                         (every? true? (map #(val-conforms? ctx %1 %2) fields (:fields info)))))
                  (:ctors d))))))))

(defn- val-conforms-one? [ctx a pt]
  (cond
    (= 'Any pt) (any-val-conforms? a)
    (= 'Int pt) (contains? a :int)
    (= 'Nat pt) (and (contains? a :int) (nonneg-term? (:nonneg ctx) (:def-of ctx) (:int a)))
    (= 'Bool pt) (contains? a :bool)
    (contains? '#{Keyword String Char Symbol} pt)
    (and (contains? a :const) (= (:ctype a) ('{Keyword :keyword String :string Char :char Symbol :symbol} pt)))
    (map? pt) (boolean (record-val-conforms? ctx a pt))
    (seq? pt) (boolean (seq-type-conforms? ctx a pt))
    (symbol? pt) (boolean (data-val-conforms? ctx a pt))
    :else false))

(defn- val-conforms? [ctx v ty]
  (let [as (reachable-alts ctx v)
        pt (plain-type ty)]
    (and (seq as) (every? (fn [[g a]] (val-conforms-one? (with-guard ctx g) a pt)) as))))

(defn- field-matches-one? [ctx fv a]
  (cond
    (contains? fv :int) (contains? a :int)
    (contains? fv :bool) (contains? a :bool)
    (contains? fv :const) (and (contains? a :const) (= (:ctype a) (:ctype fv)))
    (:seqv fv) (let [fs (:seqv fv) as (:seqv a)]
                 (and as (= (:kind as) (:kind fs)) (= (:et as) (:et fs))
                      (every? #(val-conforms? ctx % (:et fs)) (:sfx as))
                      (seqv-writes-conform? ctx as (:et fs))))
    (:amap fv) (let [fm (:amap fv) am (:amap a)]
                 (and am (= (:kt am) (:kt fm)) (= (:vt am) (:vt fm))
                      (= (:index am) (:index fm))
                      (amap-stores-conform? ctx am)))
    :else false))

(defn- field-matches? [ctx fv v']
  (or (= v' fv)
      (let [as (reachable-alts ctx v')]
        (and (seq as) (every? (fn [[g a]] (field-matches-one? (with-guard ctx g) fv a)) as)))))

(defn- record-preserves-abs?
  "Does every alternative of nxt preserve acc's exact active keys, presence
  guards, :rest presence, and abstract field types?"
  [st nxt acc]
  (let [as (alts nxt)
        acc-es (active-entries acc)
        ks (set (keys acc-es))
        ctx (conform-ctx st)]
    (and (seq as)
         (every? (fn [[mg m]]
                   (let [ctx' (with-guard ctx mg)]
                     (and (:map m)
                          (= (boolean (:rest m)) (boolean (:rest acc)))
                          (let [mes (active-entries m)]
                            (and (= ks (set (keys mes)))
                                 (every? (fn [[k [p fv]]]
                                           (let [[p' v'] (get mes k)]
                                             (and (= p' p) (field-matches? ctx' fv v'))))
                                         acc-es))))))
                 as))))

(defn- discover-unchanged
  "Fixed-point discovery of [unchanged-keys rest-unchanged?] preserved by
  step-fn over record init and seqv xs; nil when step-fn does not return
  a matching record."
  [st step-fn init xs]
  (let [init-es (active-entries init)
        all-ks (set (keys init-es))
        ew (seqv-elem-at st xs (:int (witness-key st 'Int)))]
    (loop [unchanged all-ks, rest-ok? true, iters (inc (count all-ks))]
      (when (pos? iters)
        (let [b {:id (symbol (str "%fp" (:n (swap! st update :n inc)))) :args []}
              acc (make-abs-record st {:base b :init init :unchanged unchanged :rest-ok? rest-ok?})]
          (when acc
            (let [nxt (run-step-isolated st step-fn acc ew)
                  acc-es (active-entries acc)]
              (when (record-preserves-abs? st nxt acc)
                (let [ms (mapv second (alts nxt))
                      next-ok? (and rest-ok? (every? #(and (= (:rest %) (:rest acc))
                                                           (= (:none %) (:none acc)))
                                                     ms))
                      next-un (set (for [k unchanged
                                         :when (every? #(= (get acc-es k) (get (active-entries %) k)) ms)]
                                     k))]
                  (if (and (= next-un unchanged) (= next-ok? rest-ok?))
                    [unchanged rest-ok?]
                    (recur next-un next-ok? (dec iters))))))))))))

(defn- field-val [st m k]
  (lift st (fn [mm] (or (second (get (active-entries mm) k)) {:nil true})) m))

(defn- rel-record-fields
  "Formula asserting two record values r1, r2 agree on named fields keep-ks:
  of values of several alternatives, that the ones they are agree, and of
  one that is no record, that they are equal."
  [st r1 r2 keep-ks]
  (truth (lift2 st
                (fn [r1 r2]
                  {:bool (if (and (:map r1) (:map r2))
                           (let [e1 (active-entries r1) e2 (active-entries r2)]
                             (reduce conj-f true
                                     (for [k keep-ks
                                           :let [[p1 v1] (get e1 k [false {:nil true}])
                                                 [p2 v2] (get e2 k [false {:nil true}])]]
                                       (conj-f [:iff p1 p2] [:or [:not p1] (same-equal st v1 v2)]))))
                           (same-equal st r1 r2))})
                r1 r2)))

(defn- rel-amap-at
  "Formula asserting amaps m1, m2 agree at key k on presence and value
  (restricted to record sub-keys sub-ks when non-nil)."
  [st {:keys [m1 m2 k sub-ks]}]
  (let [[p1 v1] (amap-lookup st m1 k)
        [p2 v2] (amap-lookup st m2 k)]
    (conj-f [:iff p1 p2]
            [:or [:not p1]
             (if sub-ks
               (rel-record-fields st v1 v2 sub-ks)
               (same-equal st v1 v2))])))

(defn- store-diff-keys
  "Record keys where two store chains write a literal integer on one side and
  a different value on the other."
  [m1 m2]
  (set (for [[_ _ _ r1] (:stores (:amap m1))
             [_ _ _ r2] (:stores (:amap m2))
             :when (and (:map r1) (:map r2))
             :let [e1 (active-entries r1) e2 (active-entries r2)]
             [rk [_ v1]] e1
             :let [[_ v2] (get e2 rk)]
             :when (and v2 (not= v1 v2)
                        (or (and (contains? v1 :int) (integer? (:int v1)))
                            (and (contains? v2 :int) (integer? (:int v2)))))]
         rk)))

(defn- probe-diff-subkeys
  "For mutated amap fields whose values are records, return {field-k #{keep-sub-ks}}
  dropping record sub-keys where f1 and f2 write differing literal integers."
  [st f1 f2]
  (let [{:keys [init unchanged rest-ok? xs]} f2
        b0 {:id (symbol (str "%prb" (:n (swap! st update :n inc)))) :args []}
        acc0 (make-abs-record st {:base b0 :init init :unchanged unchanged :rest-ok? rest-ok?})
        ew (seqv-elem-at st xs (:int (witness-key st 'Int)))
        p1 (when acc0 (run-step-isolated st (:step f1) acc0 ew))
        p2 (when acc0 (run-step-isolated st (:step f2) acc0 ew))]
    (when (and acc0 (record-preserves-abs? st p1 acc0) (record-preserves-abs? st p2 acc0))
      (into {}
            (for [[_ k v] (:map init)
                  :when (and (not (contains? unchanged k)) (:amap v) (map? (:vt (:amap v))))
                  :let [m1 (field-val st p1 k) m2 (field-val st p2 k)
                        drop-ks (when (and (:amap m1) (:amap m2)) (store-diff-keys m1 m2))
                        all-rks (when (and (:amap m1) (:amap m2))
                                  (set (for [[_ _ _ r] (concat (:stores (:amap m1)) (:stores (:amap m2)))
                                             :when (:map r)
                                             rk (keys (active-entries r))]
                                         rk)))
                        keep-ks (into #{} (remove drop-ks) all-rks)]
                  :when (and (seq drop-ks) (seq keep-ks))]
              [k keep-ks])))))

(defn- bisim-reads-of
  "Keys read or stored on mutated amap field k during the bisimulation step."
  [st {:keys [acc1 acc2 s1-m s2-m kw k]}]
  (let [bid1 (:id (:base (:amap (field-val st acc1 k))))
        bid2 (:id (:base (:amap (field-val st acc2 k))))
        brs (for [[[bid _ ks] _] (:base-reads @st)
                  :when (and (or (= bid bid1) (= bid bid2)) (= 1 (count ks)))]
              {:int (first ks)})
        stores (concat (map second (:stores (:amap s1-m)))
                       (map second (:stores (:amap s2-m))))]
    (vec (distinct (concat [kw] brs stores)))))

(defn- register-bisim-steps!
  "Register bisimulation conclusion at each ground key of both folds' outputs."
  [st f1 f2 {:keys [mut-ks sub-map bisim]}]
  (doseq [[k _] mut-ks
          :let [o1 (field-val st (:out f1) k)
                o2 (field-val st (:out f2) k)
                sk (get sub-map k)
                fact (with-same (fn [gk] [:=> bisim (rel-amap-at st {:m1 o1 :m2 o2 :k gk :sub-ks sk})]))]]
    (swap! st update :key-steps (fnil conj [])
           {:base (:base (:amap o1)) :src o1 :fact fact}
           {:base (:base (:amap o2)) :src o2 :fact fact})))

(defn- bisim-axiom!
  "Build and assert the bisimulation implication [:=> [:=> hyps concl] bisim]
  for mutated amap fields mut-ks, and register its output key-steps."
  [st f1 f2 {:keys [acc1 acc2 s1-fs s2-fs w mut-ks sub-map]}]
  (let [kws (into {} (for [[k m] mut-ks] [k (witness-key st (:kt m))]))
        hyps (reduce conj-f [:and [:<= 0 w] [:< w (seq-count (:xs f2))]]
                     (for [[k _] mut-ks
                           rk (bisim-reads-of st {:acc1 acc1 :acc2 acc2
                                                  :s1-m (get s1-fs k) :s2-m (get s2-fs k)
                                                  :kw (get kws k) :k k})]
                       (rel-amap-at st {:m1 (field-val st acc1 k) :m2 (field-val st acc2 k)
                                        :k rk :sub-ks (get sub-map k)})))
        concl (reduce conj-f true
                      (for [[k _] mut-ks]
                        (rel-amap-at st {:m1 (get s1-fs k) :m2 (get s2-fs k)
                                         :k (get kws k) :sub-ks (get sub-map k)})))
        bisim (fresh! st :bool)]
    (swap! st update :defs conj [:=> [:=> hyps concl] bisim])
    (register-bisim-steps! st f1 f2 {:mut-ks mut-ks :sub-map sub-map :bisim bisim})))

(defn- emit-fold-bisim!
  "Emit one bisimulation-induction axiom relating folds f1 and f2 under sub-map
  {field-k #{keep-record-subkeys} or nil}: if R(acc1, acc2) => R(step1, step2)
  at fresh acc1, acc2, w, kw, then R(out1, out2) at every ground key."
  [st f1 f2 sub-map]
  (let [{:keys [xs init unchanged rest-ok?]} f2
        mut-ks (vec (for [[_ k v] (:map init)
                          :when (and (not (contains? unchanged k)) (:amap v))]
                      [k (:amap v)]))
        b1 {:id (symbol (str "%fa" (:n (swap! st update :n inc)))) :args []}
        b2 {:id (symbol (str "%fb" (:n (swap! st update :n inc)))) :args []}
        acc1 (make-abs-record st {:base b1 :init init :unchanged unchanged :rest-ok? rest-ok?})
        acc2 (make-abs-record st {:base b2 :init init :unchanged unchanged :rest-ok? rest-ok?})
        w (:int (witness-key st 'Int))
        ew (seqv-elem-at st xs w)]
    (when (and acc1 acc2 (seq mut-ks))
      (let [s1 (run-step-isolated st (:step f1) acc1 ew)
            s2 (run-step-isolated st (:step f2) acc2 ew)]
        (when (and (record-preserves-abs? st s1 acc1) (record-preserves-abs? st s2 acc2))
          (let [s1-fs (into {} (for [[k _] mut-ks] [k (field-val st s1 k)]))
                s2-fs (into {} (for [[k _] mut-ks] [k (field-val st s2 k)]))]
            (when (every? (fn [[k _]] (and (:amap (get s1-fs k)) (:amap (get s2-fs k)))) mut-ks)
              (bisim-axiom! st f1 f2 {:acc1 acc1 :acc2 acc2 :s1-fs s1-fs :s2-fs s2-fs
                                      :w w :mut-ks mut-ks :sub-map sub-map}))))))))

(defn- fold-agree!
  "Relate a new fold f2 over xs from init with any earlier fold f1 over the
  same xs and init via sound bisimulation induction."
  [st f2]
  (doseq [f1 (:folds @st)
          :when (and (= (:xs f1) (:xs f2))
                     (= (:init f1) (:init f2))
                     (= (:unchanged f1) (:unchanged f2))
                     (= (:rest-ok? f1) (:rest-ok? f2)))]
    (emit-fold-bisim! st f1 f2 {})
    (when-let [sub (probe-diff-subkeys st f1 f2)]
      (when (seq sub)
        (emit-fold-bisim! st f1 f2 sub))))
  (swap! st update :folds (fnil conj []) f2))

(defn- seqv-record-fold
  "(reduce step-fn init xs) for record init and seqv xs of unknown length:
  fixed-point discovery of unchanged fields, :total throw check on an abstract
  step, and bisimulation induction against other folds over the same xs/init."
  [st step-fn init xs]
  (let [[unchanged rest-ok?] (or (discover-unchanged st step-fn init xs)
                                 (give-up! "reduce over a collection of unknown order"))
        n (seq-count xs)
        out-base {:id (symbol (str "%fold" (:n (swap! st update :n inc)))) :args []}
        out-nz (or (make-abs-record st {:base out-base :init init :unchanged unchanged :rest-ok? rest-ok?})
                   (give-up! "reduce over a collection of unknown order"))]
    (when (:total @st)
      (let [tb {:id (symbol (str "%ftot" (:n (swap! st update :n inc)))) :args []}
            acc-t (make-abs-record st {:base tb :init init :unchanged unchanged :rest-ok? rest-ok?})
            w (:int (witness-key st 'Int))
            ew (seqv-elem-at st xs w)]
        (on-path st [:and [:<= 0 w] [:< w n]]
                 #(guarded st (fn [a] (apply-fn st step-fn [a ew])) acc-t))))
    ;; what relates two folds is said whatever path either is on
    (off-path st #(fold-agree! st {:xs xs :init init :step step-fn :out out-nz
                                   :unchanged unchanged :rest-ok? rest-ok?}))
    (merge-values st (define! st :bool [:= n 0]) init out-nz)))

(defn- seq-scalar-fold
  "(reduce step-fn init xs) for an opaque seqable (List T) and scalar :int or :bool init:
  abstract the accumulator to a fresh scalar of the same kind and the element to a fresh
  value of (:elem-ty xs), run one abstract step on the current path so any reachable throw
  is recorded, and verify every reachable step result preserves that scalar kind."
  [st step-fn init xs]
  (let [kind (cond (contains? init :int) :int
                   (contains? init :bool) :bool)
        elem-ty (:elem-ty xs)]
    (when-not kind
      (give-up! "reduce over a collection of unknown order"))
    (give-up-on-nan! elem-ty)
    (let [acc (if (= :int kind) {:int (fresh! st :int)} {:bool (fresh! st :bool)})
          facts (atom [])
          elem (var-value st facts elem-ty (:tenv @st) 'elem)
          _ (swap! st update :defs conj-all @facts)
          res (guarded st (fn [a] (apply-fn st step-fn [a elem])) acc)
          atoms (path-atoms st (:path @st))
          live (filterv (fn [[g _]] (not (path-contradicts? atoms g))) (alts res))]
      (when-not (and (seq live)
                     (every? (fn [[_ v]] (and (map? v) (contains? v kind))) live))
        (give-up! "reduce over a collection of unknown order"))
      (swap! st assoc :acc-fold true)
      (if (= :int kind)
        {:int (fresh! st :int)}
        {:bool (fresh! st :bool)}))))

(defn- reduced-from
  "(reduce a b xs)."
  [st a b xs]
  (cond (:nil xs) b
        (and (plus? a) (as-view xs) (not (:vec xs)))
        ;; over nothing it is b, whatever that is
        (if-not (and (map? b) (contains? b :int))
          (give-up! "a sum that starts from a value that is not an integer")
          {:int [:+ (int-of b) (view-agg st (as-view xs) :sum)]})
        (:vec xs) (reduce (fn [acc x] (apply-fn st a [acc x])) b (:vec xs))
        ;; a step that sets the entry's own key from what
        ;; acc holds there: a map of unknown size folded
        ;; key by key, in any order the same
        (and (or (:amap xs) (:mmap xs)) (keyed-step st a))
        (lift st (fn [init] {:mmap {:op :fold :a init :b xs :step ((keyed-step st a) init)}}) b)
        (:seqv xs)
        (lift st (fn [init]
                   (if (:map init)
                     (seqv-record-fold st a init xs)
                     (give-up! "reduce over a collection of unknown order")))
              b)
        (and (:opaque xs) (:seqable xs) (:elem-ty xs))
        (lift st (fn [init] (seq-scalar-fold st a init xs)) b)
        :else (give-up! "reduce over a collection of unknown order")))

(defn- core-reduce [st _ [a b c :as args]]
  (if (= 3 (count args))
    (lift st (fn [xs] (reduced-from st a b xs)) c)
    ;; with no initial value
    (lift st (fn [xs] (reduced-whole st a xs)) b)))

(def ^:private compare-ops
  {'<= :<=, '< :<, '>= :>=, '> :>})

(defn- compare-op-of [f]
  (when (and (:named f) (= :cfn (first (:named f))))
    (let [s (some-> (second (:named f)) name symbol)]
      (when (contains? compare-ops s) s))))

(defn- apply-compare-seqv
  "(apply op xs) for op in #{<= < >= >} over a :seqv or a mapped view of one."
  [st op s steps]
  (let [cmp (compare-ops op)
        n (seq-count s)
        ;; of elements that are not all integers it may throw or not, by
        ;; where they are: (apply <= [:a]) is true
        el (fn [i]
             (let [[_ v0] (seq-nth st s i)
                   [_ v] (run-steps st steps true v0 {:int i})]
               (if (and (map? v) (contains? v :int))
                 v
                 (give-up! (str "apply of " op " to values not known to be integers")))))
        mark (path-mark st)]
    (record-throw! st [:= n 0])
    ;; an element's place in xs is read, so a throw of the mapped fn counts
    (when (:total @st)
      (let [g (:gen @st 0)
            w (:int (witness-key st 'Int))]
        (try (swap! st assoc :gen (inc max-gen))
             (on-path st [:and [:<= 0 w] [:< w n]] #(guarded st (fn [_] (el w)) nil))
             (finally (swap! st assoc :gen g)))))
    (let [pol (read-pol! st)
          pos? (= :pos pol)
          neg-only? (and (= :neg pol) (:has-hyps @st))
          b (fresh! st :bool)]
      (when-not pos?
        (let [w (:int (witness-key st 'Int))
              t1 (int-of (el w))
              t2 (int-of (el [:+ w 1]))
              fails [:and [:<= 0 w] [:< [:+ w 1] n] [:not [cmp t1 t2]]]]
          (facts! st mark [[:=> [:not b] fails]])))
      (when-not neg-only?
        (swap! st update :pair-quants (fnil conj [])
               {:base (:base (:seqv s)) :src s :gen (:gen @st 0)
                :at-pair (fn [ix iy]
                           (let [i (:int ix) j (:int iy)
                                 ti (int-of (el i)) tj (int-of (el j))]
                             [:and [:=> b [:=> [:and [:<= 0 i] [:< i j] [:< j n]] [cmp ti tj]]]
                                   [:=> b [:=> [:and [:<= 0 j] [:< j i] [:< i n]] [cmp tj ti]]]]))}))
      (merge-values st (define! st :bool [:> n 0]) {:bool b} :bottom))))

(defn- apply-compare [st op xs]
  (cond
    (:nil xs) (throws!)
    (:vec xs) (if (empty? (:vec xs)) (throws!) (core* st op (:vec xs)))
    (:seqv xs) (apply-compare-seqv st op xs [])
    (and (:view xs) (:seqv (:src (:view xs)))
         (every? #(contains? #{:map :map-indexed} (first %)) (:steps (:view xs))))
    (apply-compare-seqv st op (:src (:view xs)) (:steps (:view xs)))
    :else (give-up! (str "apply of " op " to a collection of unknown size"))))

;; (apply + xs): the sum of xs; (apply <= / < / >= / > xs): order check
(defn- core-apply [st _ [a b :as args]]
  (cond
    (and (= 2 (count args)) (plus? a))
    (lift st (fn [xs] (cond (as-view xs) {:int (view-agg st (as-view xs) :sum)}
                            (:nil xs) {:int 0}
                            :else (core* st '+ (seq-of xs))))
          b)
    (and (= 2 (count args)) (compare-op-of a))
    (let [op (compare-op-of a)]
      (lift st (fn [xs] (apply-compare st op xs)) b))
    :else (give-up! "apply of other than + to one collection")))

;; the vector forms, as the seq forms: vector? of them is not decided
;; mapv and filterv are map's and filter's elements, as a vector: read as
;; map and filter alone they were seqs, and (vector? (mapv f xs)) false
;; (writ-c7d.44)
(defn- core-mapv [st _ args] (core* st 'vec [(core* st 'map args)]))

(defn- core-filterv [st _ args] (core* st 'vec [(core* st 'filter args)]))

(defn- core-not-any? [st _ args]
  {:bool [:not (with-pol st (flip-pol (:pol @st :both)) #(truth (core* st 'some args)))]})

;; second is the first of the rest, next the seq of it, for a value
;; of unknown shape as for any
(defn- core-second [st _ [a]]
  (lift st (fn [x] (cond
                     (:seqv x) (core* st 'first [(seq-rest st x)])
                     (opaque-seq? x)
                     (do (check-opaque-seq! st 'second x)
                         (core* st 'first [(opaque-rest st x)]))
                     :else
                     (or (second (seq-of x)) {:nil true})))
        a))

(defn- core-next [st _ [a]]
  (lift st (fn [x] (cond
                     (:seqv x) (core* st 'seq [(seq-rest st x)])
                     (opaque-seq? x)
                     (do (check-opaque-seq! st 'next x)
                         (core* st 'seq [(opaque-rest st x)]))
                     :else (let [r (vec (rest (seq-of x)))] (if (seq r) {:vec r :kind :seq} {:nil true}))))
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
    (if (some #(= :bottom %) args)
      ;; an argument that threw, noted where it did
      :bottom
      (cond-> (h st f args)
        ;; a lookup gives the entry itself; any other fn may make a value
        ;; anew, equal to an entry but not that object (value/own-entry)
        (not (contains? '#{get get-in identity} f)) unmark))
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
    (record-throw! st [:not (truth (ev st (zipmap params vs) (intern-cached! st :interned-reqs f term)))]))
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
      (record-throw! st [:not (truth (ev st (zipmap params vs) (intern-cached! st :interned-reqs f term)))]))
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
  same wherever it is used, its evaluation depending on nothing but k,
  current :total mode (so totality-only obligations are never skipped by a
  hypothesis-cached body), and current polarity when consulted."
  ([st k thunk] (run-once st k thunk nil))
  ([st k thunk around]
   (let [tk [k (boolean (:total @st))]
         pol (:pol @st :both)
         hit (or (get-in @st [:memo tk])
                 (when-let [e (get-in @st [:memo [tk pol]])]
                   (swap! st update :pol-reads (fnil inc 0))
                   e))
         [r tau ws] (or hit
                        (let [{:keys [path throws walks]} @st
                              reads0 (:pol-reads @st 0)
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
                                             (swap! st assoc :path path :throws throws :walks walks)))
                              pol-dep? (not= reads0 (:pol-reads @st 0))]
                          (swap! st assoc-in [:memo (if pol-dep? [tk pol] tk)] [r tau ws])
                          [r tau ws]))]
     (record-throw! st tau)
     ;; a value that rests on a walk, reused where no walk may be noted:
     ;; outside, as the walk itself would be
     (when (seq ws)
       (when-not (:walks @st) (give-up! "the entries of a record, which may hold keys it does not name"))
       (doseq [w ws] (note-walk! st w)))
     r)))

(defn- sym-vector?
  "Is symbolic value v proven to be a Clojure vector on the current path?"
  [st v]
  (cond
    (= :bottom v) true
    (:vec v) (= :vector (:kind v))
    (:seqv v) (= :vector (:kind (:seqv v)))
    (:view v) (= :vector (:kind (:view v)))
    (and (:set v) (:ordered (:set v))) (= :vector (:kind (:set v)))
    (:union v) (let [atoms (path-atoms st (:path @st))
                     live (filterv (fn [[g _]] (not (path-contradicts? atoms g))) (:union v))]
                 (when (< (count live) (count (:union v))) (path-used! st))
                 (every? (fn [[_ x]] (sym-vector? st x)) live))
    :else false))

(defn- vector-params-ok?
  "Do symbolic arguments vs satisfy every vector-specialized parameter of def d?"
  [st {:keys [params vector-params]} vs]
  (or (empty? vector-params)
      (and (= (count params) (count vs))
           (every? (fn [[p v]] (or (not (contains? vector-params p)) (sym-vector? st v)))
                   (map vector params vs)))))

(defn- app-body
  [st f vs d]
  (when-not (vector-params-ok? st d vs)
    (give-up! (str "calling `" f "` with a non-vector argument")))
  (swap! st update :used (fnil conj #{}) f)
  (let [body (intern-cached! st :interned-defs f (:body d))]
    (run-once st [f vs (marks vs) *same*] #(ev st (zipmap (:params d) vs) body)
              (when (:recursive? d)
                (fn [thunk]
                  (swap! st #(-> % (update :depth (fnil inc 0))
                                 (update :calls conj [f (mapv sig vs)])))
                  (try (thunk)
                       (finally (swap! st #(-> % (update :depth dec) (update :calls pop))))))))))

(defn- ev-if-body
  "The value of (if test then else) under env."
  [st env x]
  (let [pol (:pol @st :both)
        test-t (nth x 1) then-t (nth x 2) else-t (nth x 3)
        same-then? (same-term? st test-t then-t)
        same-else? (same-term? st test-t else-t)
        c-pol (cond (or (= [:lit false] else-t) same-else? same-then?) pol
                    (= [:lit true] else-t) (flip-pol pol)
                    :else :both)
        v-test (with-pol st c-pol #(ev st env test-t))
        c (truth v-test)
        c (if (or (boolean? c) (symbol? c)) c (define! st :bool c))]
    (cond
      ;; a test known either way: only its branch runs, as in Clojure
      (true? c) (if same-then? v-test (ev st env then-t))
      (false? c) (if same-else? v-test (ev st env else-t))
      ;; each branch is evaluated on its own path, so a throw in it
      ;; counts only when the test takes it there
      ;; a branch that gives up where the path cannot be taken is pruned
      :else (merge-values st c
                          (if same-then?
                            v-test
                            (on-path st c #(pruned st (fn [] (ev st env then-t)))))
                          (if same-else?
                            v-test
                            (on-path st [:not c] #(pruned st (fn [] (ev st env else-t)))))))))

(defn- ev-if-shared
  "Run a shared `if` node once on a path of its own (as `ev-fn` does), so a
  DAG of shared subterms does not unroll into an exponential formula; if it
  gives up off-path, fall back to the caller's path."
  [st it env x]
  (let [id (.get (:id-of it) x)
        vs (cached-vars it id x)
        captured (into (sorted-map) (for [v vs :when (contains? env v)] [v (get env v)]))
        k [:if id captured (marks (vals captured)) *same* (:gen @st 0)]
        tk [k (boolean (:total @st))]]
    (if (contains? (:no-off-path @st) tk)
      (ev-if-body st env x)
      (try (run-once st k #(ev-if-body st captured x))
           (catch clojure.lang.ExceptionInfo e
             (let [d (ex-data e)]
               (if (and (:writ.prove.symbolic/outside d) (not (:writ.prove.symbolic/spent d)))
                 (do (swap! st update :no-off-path (fnil conj #{}) tk)
                     (ev-if-body st env x))
                 (throw e))))))))

(defn- ev-if
  "The value of (if test then else) under env."
  [st env x]
  (let [it (:intern @st)]
    (if (and it (> (or (.get (:counts it) x) 0) 1))
      (ev-if-shared st it env x)
      (ev-if-body st env x))))

(def ^:private pol-preserving-fns
  '#{every? some not-any? empty? seq count apply})

(defn- distinct-count-eq?
  "Is (= a b) comparing (count x) with (count (distinct x))?"
  [st a b]
  (let [cnt? #(and (vector? %) (= :call (first %)) (= 'count (second %)) (= 3 (count %)))
        dst? #(and (vector? %) (= :call (first %)) (= 'distinct (second %)) (= 3 (count %)))]
    (and (cnt? a) (cnt? b)
         (or (and (dst? (nth b 2)) (same-term? st (nth a 2) (nth (nth b 2) 2)))
             (and (dst? (nth a 2)) (same-term? st (nth b 2) (nth (nth a 2) 2)))))))

(def ^:private takes-nil-as-empty
  "Fns of a collection, their last argument, that give for nil what they
  give for an empty seq."
  '#{every? not-every? some not-any? filter remove keep map mapcat mapv filterv map-indexed
     distinct count empty? seq set vec sort sort-by reduce first rest into})

(defn- ev-args
  "The values under env of args ts of core fn f.  The keys or vals of a map
  of unknown size are nil where it is empty, which takes a quantifier to
  say; f, where it cannot tell nil from an empty seq, reads them as a seq
  that may be empty."
  [st env f ts]
  (let [t (last ts)
        proj ('{keys :keys vals :vals} (when (and (= :call (head t)) (= 3 (count t))) (second t)))]
    (if (and proj (contains? takes-nil-as-empty f))
      (conj (mapv #(ev st env %) (butlast ts))
            (lift st (fn [m] (if (:amap m) (view-of m proj) (core* st (second t) [m])))
                  (ev st env (nth t 2))))
      (mapv #(ev st env %) ts))))

(defn- ev-call
  "The value of a call of a clojure.core fn under env."
  [st env x]
  (let [f (second x)
        pol (:pol @st :both)]
    (cond
      (= 'writ.prove.term/strict f)
      (do (when (:total @st) (with-pol st :both #(ev st env (nth x 2))))
          (ev st env (nth x 3)))
      (= 'not f)
      (folded (core st f (with-pol st (flip-pol pol) #(mapv (fn [a] (ev st env a)) (drop 2 x)))))
      (= 'boolean f)
      (folded (core st f (mapv #(ev st env %) (drop 2 x))))
      (and (= '= f) (= 4 (count x)) (distinct-count-eq? st (nth x 2) (nth x 3)))
      (folded (core st f (mapv #(ev st env %) (drop 2 x))))
      (contains? pol-preserving-fns f)
      (let [args (with-pol st :both #(ev-args st env f (drop 2 x)))]
        (folded (core st f args)))
      :else
      (with-pol st :both #(folded (core st f (ev-args st env f (drop 2 x))))))))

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
  (let [k (t/sq-kind x)]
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
                           (or (= :seq (:kind x)) (= :seq (:kind (:seqv x))) (:nil x)) (throws!)
                           (or (:vec x) (:seqv x)) (give-up! "applying a value not known to be a vector")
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
      :app (let [[_ f & args] x]
             (app st f (with-pol st :both #(mapv (fn [a] (ev st env a)) args))))
      :fn (ev-fn st env x)
      :cfn (let [f (second x)] {:fn (fn [vs] (folded (core st f vs))) :named x})
      :dfn (let [f (second x)] {:fn (fn [vs] (app st f vs)) :named x})
      :ap (let [[_ f & args] x]
            (apply-value st (ev st env f) (with-pol st :both #(mapv (fn [a] (ev st env a)) args))))
      (ev-arith st env x))))
