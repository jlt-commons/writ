(ns writ.prove.symbolic.views
  "The views quantified tests walk over a map of unknown size or a
  vector of unknown length: every? and some, counts and sums, distinct and
  sort."
  (:require [writ.prove.symbolic.state :refer [give-up! conj-all fresh! define! conj-f path-mark facts! off-path
                                               on-path read-pol! with-pol flip-pol guarded fold]]
            [writ.prove.symbolic.value :refer [alts give-up-on-nan! union-of truth]]
            [writ.prove.symbolic.unbounded :refer [uf! plain-type loose-type of-shape? template key-terms max-gen
                                                   seq-elem seq-slice-has seq-count view-step view-base contribution]]
            [writ.prove.symbolic.vars :refer [witness-key]]
            [writ.prove.symbolic.coll :refer [same-equal with-same as-= live-stores same-key amap-lookup
                                              run-steps apply-fn]]
            [writ.prove.symbolic.signature :refer [fn-sig view-sig]]))

(declare stray-elems view-agg)

(defn view-at
  "[c e]: whether the view has an element at key x -- a map's key, an index
  into a vector's base -- and the element."
  [st v x]
  (let [{:keys [src proj steps]} (:view v)]
    (cond
      (:amap src)
      (let [[pres val] (amap-lookup st src x)
            e0 (case proj :vals val :keys x :entries {:vec [x val] :kind :vector :entry true})]
        (run-steps st steps pres e0))
      ;; a range's element at key x is x, there when x is in its bounds
      (:range src)
      (let [[l h] (:range src)]
        (if (contains? x :int)
          (run-steps st steps [:and [:<= l (:int x)] [:< (:int x) h]] x {:int [:- (:int x) l]})
          (run-steps st steps false x nil)))
      :else
      (run-steps st steps (seq-slice-has src x) (seq-elem st src (:int x))
                 ;; its place in the view: from the slice's start
                 (when (contains? x :int) {:int [:- (:int x) (:off (:seqv src))]})))))

(defn- view-extra
  "[[c e] ...]: the elements a view has that no key of its base holds -- the
  known elements after a vector's slice -- after its filters and maps."
  [st v]
  (let [{:keys [src steps]} (:view v)]
    (if (:seqv src)
      (vec (map-indexed (fn [i e] (run-steps st steps true e {:int [:+ (:len (:seqv src)) i]}))
                        (:sfx (:seqv src))))
      [])))

(defn- anywhere
  "[[c e] ...]: the elements view v may have, as they are at a key of no
  kind in particular, at the keys it was given and after its slice.  What
  v's own steps throw on is not noted again.  The key seeds the quantified
  facts only when seeds? says so."
  [st v seeds?]
  (let [{:keys [gen throws]} @st
        [_ kt] (view-base v)]
    (try (when-not seeds? (swap! st assoc :gen (inc max-gen)))
         (vec (concat [(view-at st v (witness-key st kt))] (stray-elems st v) (view-extra st v)))
         (finally (swap! st assoc :throws throws :gen (or gen 0))))))

(defn step-view
  "View v with one more step, [:map f] and the like.  Its elements are not
  made until they are read, and a count reads none: where a throw must be
  ruled out (:total), f is run here at any element."
  [st v [_ f :as step]]
  (let [args (fn [x] (if (= :map-indexed (first step)) [{:int (fresh! st :int)} x] [x]))
        run (fn [e] (guarded st #(apply-fn st f (args %)) e))]
    (when (and f (:total @st))
      (with-pol st :both
        #(doseq [[c e] (anywhere st v true)]
           (on-path st c (fn [] (run e))))))
    (view-step v step)))

(defn- of-key-type?
  "Is key value k one a fresh key of type kt may stand for, whatever k is?"
  [kt k]
  (let [kt (plain-type kt)]
    (cond (= 'Int kt) (contains? k :int)
          (= 'Nat kt) (and (integer? (:int k)) (<= 0 (:int k)))
          (contains? '#{Keyword String Char Symbol} kt)
          (= (:ctype k) ('{Keyword :keyword String :string Char :char Symbol :symbol} kt))
          :else false)))

(defn- stray-elems
  "[[c e] ...]: the elements view v of a map has at the keys it was given
  that may not be of its base's key type, as (assoc m -1 x) of a (Map Nat
  Int) has: a fresh key of that type never stands for one."
  [st v]
  (let [src (:src (:view v))]
    (vec (for [[_ k] (when (:amap src) (live-stores (:amap src)))
               :when (not (of-key-type? (:kt (:amap src)) k))
               [g k1] (alts k)
               :let [[c e] (view-at st v k1)]]
           [(conj-f g c) e]))))

(defn for-all!
  "The formula for 'f holds of every element of view v': a boolean with its
  failing side now, at a fresh witness key or one of another type than the
  base's (stray-elems), and its holding side at each key the formula
  reads, when quantifiers are instantiated; and f at each element the
  view has that no key holds.  In positive (assumed) polarity,
  the failing side is omitted: it only weakens the antecedent."
  [st v f]
  (let [[base kt] (view-base v)
        pol (read-pol! st)
        g (:gen @st 0)]
    ;; where a throw must be ruled out: f run at a key of its own, apart
    ;; from the witness, on the path where the view has an element there,
    ;; so what it throws on counts for every key
    (when (:total @st)
      (let [w2 (witness-key st kt)
            [c2 e2] (view-at st v w2)]
        (with-pol st :both #(on-path st c2 (fn [] (guarded st (fn [e] (apply-fn st f [e])) e2))))))
    (let [mark (path-mark st)
          b (fresh! st :bool)
          pos? (and (= :pos pol) (not (:range (:src (:view v)))))
          neg-only? (and (= :neg pol) (:has-hyps @st))
          [w fails] (when-not pos?
                      (let [w (witness-key st kt)
                            _ (when (:range (:src (:view v)))
                                (swap! st update :range-keys (fnil conj #{}) (:int w)))
                            [c e] (view-at st v w)
                            ;; evaluated one generation deeper for :both so nested dead
                            ;; quantifiers inside a witness do not cascade; a goal-only
                            ;; Skolem witness stays at the same generation
                            f-res (try (when-not neg-only? (swap! st assoc :gen (inc g)))
                                       (with-pol st (if neg-only? :neg :both) #(truth (apply-fn st f [e])))
                                       (finally (swap! st assoc :gen g)))]
                        [w (conj-f c [:not f-res])]))
          fails (when-not pos?
                  ;; the holding side is read at a stray key too, so b is said to fail at one
                  (reduce (fn [acc [c e]]
                            [:or acc (conj-f c [:not (with-pol st :both
                                                       (fn [] (truth (on-path st c #(guarded st (fn [x] (apply-fn st f [x])) e)))))])])
                          fails (stray-elems st v)))
          extra (reduce conj-f true (for [[c e] (view-extra st v)]
                                      [:or [:not c] (truth (apply-fn st f [e]))]))]
      (when-not pos? (facts! st mark [[:=> [:not b] fails]]))
      (swap! st #(-> %
                     (cond-> (and (not pos?) (< g max-gen))
                       (update-in [:ground (:id base) (:args base)] (fnil conj []) w))
                     (cond-> (not neg-only?)
                       (update :quants (fnil conj []) {:b b :view v :f f :gen g :pol pol}))))
      (conj-f b extra))))

(defn negated [st f]
  {:fn (fn [vs] {:bool [:not (with-pol st (flip-pol (:pol @st :both)) #(truth (apply-fn st f vs)))]})
   :derived [:not f]})

(defn exists!
  "The formula for 'f holds of some element of view v'."
  [st v f]
  [:not (with-pol st (flip-pol (:pol @st :both)) #(for-all! st v (negated st f)))])

(defn some-in!
  "(some f v) over view v: true when f holds of some element and its
  values are booleans, or the element itself when f is a set of one; nil
  when it holds of none."
  [st v f]
  (let [ex (exists! st v f)
        one (when (and (:set f) (= 1 (count (:elems (:set f)))) (true? (ffirst (:elems (:set f)))))
              (second (first (:elems (:set f)))))]
    (cond
      (and one (or (contains? one :int) (contains? one :const)))
      (union-of st [[ex one] [[:not ex] {:nil true}]])
      ;; f at an element of no key in particular: the kind of value it gives;
      ;; probed past max-gen so the probe key never seeds quantifier instances
      (let [[_ kt] (view-base v)
            g (:gen @st 0)
            probe (try (swap! st assoc :gen (inc max-gen))
                       (apply-fn st f [(second (view-at st v (witness-key st kt)))])
                       (finally (swap! st assoc :gen g)))]
        (every? #(or (contains? (second %) :bool) (:nil (second %)))
                (mapcat alts (cons probe (map (fn [[c e]] (on-path st c #(guarded st (fn [x] (apply-fn st f [x])) e)))
                                              (stray-elems st v))))))
      (union-of st [[ex {:bool true}] [[:not ex] {:nil true}]])
      :else (give-up! "some over a collection of unknown size, of a fn that gives other than booleans"))))

(defn- agree!
  "Two aggregates of one kind over one base, of different fns, are equal
  when what they add agrees at a fresh key or index -- enough, since if
  they disagreed anywhere the solver could choose that place.  Noted for
  the new aggregate a against each one before it."
  [st a]
  (let [g (:gen @st 0)]
    (doseq [b (:aggs @st)
            ;; the same fn closing over other values is related by congruence
            ;; already; only different fns need agreeing
            :while (< (count (:agreed @st)) 32)
            :when (and (= (:kind a) (:kind b)) (= (:base a) (:base b))
                       (not= (first (:sig a)) (first (:sig b)))
                       (not (contains? (:agreed @st) [(:sig a) (:sig b)])))]
      (let [mark (path-mark st)
            w (witness-key st (:kt a))
            ;; when triggered inside a quantifier instance, do not seed new
            ;; ground keys (prevents feedback loops across quantifiers)
            agree (try (when (pos? g) (swap! st assoc :gen (inc max-gen)))
                       [:= ((:adds a) w) ((:adds b) w)]
                       (finally (swap! st assoc :gen g)))
            points (distinct (concat (:points a) (:points b)))
            same (if (seq points)
                   (into [:and true] (for [t points] [:= ((:at a) t) ((:at b) t)]))
                   [:= (first ((:at a) nil)) (first ((:at b) nil))])]
        (facts! st mark [[:=> agree same]])
        (swap! st update :agreed (fnil conj #{}) [(:sig a) (:sig b)]))))
  (swap! st update :aggs (fnil conj []) a))

(defn- base-view-count
  "The count of view v, assuming v has no :distinct step."
  [st v]
  (let [src (:src (:view v))]
    (if (and (:seqv src)
             (every? #(contains? #{:map :map-indexed} (first %)) (:steps (:view v))))
      (seq-count src)
      (view-agg st v :count))))

(defn- already-distinct-view?
  "Is every element of view v already distinct by construction (keys or entries
  of a map, integers of a range, or a sequence known distinct, filtered only)?"
  [v]
  (let [{:keys [src proj steps]} (:view v)]
    (and (every? #(= :filter (first %)) steps)
         (or (:range src)
             (and (:seqv src) (:distinct (:seqv src)))
             (and (:amap src) (contains? #{:keys :entries} proj))))))

(defn- distinct-memo-key [v]
  (let [{:keys [src proj steps]} (:view v)]
    [(if (:seqv src) (update src :seqv dissoc :kind) src)
     proj (or (view-sig v) steps)]))

(defn- distinct-fail-side!
  "Emit the failing side of pairwise distinctness for nd = (= c-dist c-all):
  if not nd, some pair of elements in v are equal."
  [st v nd {:keys [base kt src extras eq-elem]}]
  (let [g (:gen @st 0)
        [w1 w2 c1 e1 c2 e2]
        (try (when (pos? g) (swap! st assoc :gen (inc g)))
             (let [w1 (witness-key st kt)
                   w2 (witness-key st kt)
                   [c1 e1] (view-at st v w1)
                   [c2 e2] (view-at st v w2)]
               [w1 w2 c1 e1 c2 e2])
             (finally (swap! st assoc :gen g)))
        diff-k (fn [x y] (if (:seqv src) [:< (:int x) (:int y)] [:not (same-key st x y)]))
        dup-base (conj-f (conj-f c1 c2) (conj-f (diff-k w1 w2) (eq-elem e1 e2)))
        dup-sb (for [[cs es] extras] (conj-f (conj-f c1 cs) (eq-elem e1 es)))
        dup-ss (for [i (range (count extras)) j (range (inc i) (count extras))
                     :let [[ci ei] (nth extras i) [cj ej] (nth extras j)]]
                 (conj-f (conj-f ci cj) (eq-elem ei ej)))]
    (swap! st #(-> %
                   (update :defs conj [:=> [:not nd] (into [:or dup-base] (concat dup-sb dup-ss))])
                   (cond-> (< g max-gen)
                     (update-in [:ground (:id base) (:args base)] (fnil into []) [w1 w2]))))))

(defn- distinct-hold-side!
  "Register the holding side of pairwise distinctness for nd in :pair-quants."
  [st v nd {:keys [base src extras eq-elem]}]
  (let [ss-facts (for [i (range (count extras)) j (range (inc i) (count extras))
                       :let [[ci ei] (nth extras i) [cj ej] (nth extras j)]]
                   [:=> nd [:=> (conj-f ci cj) [:not (eq-elem ei ej)]]])]
    (swap! st #(-> %
                   (update :defs conj-all ss-facts)
                   (update :pair-quants (fnil conj [])
                           {:base base :src src :gen (:gen % 0)
                            :at-key (when (seq extras)
                                      (fn [x]
                                        (let [[cx ex] (view-at st v x)]
                                          (into [:and true]
                                                (for [[cs es] extras]
                                                  [:=> nd [:=> (conj-f cx cs) [:not (eq-elem ex es)]]])))))
                            :at-pair (fn [x y]
                                       (let [[cx ex] (view-at st v x)
                                             [cy ey] (view-at st v y)
                                             neq (if (:seqv src)
                                                   [:not [:= (:int x) (:int y)]]
                                                   [:not (same-key st x y)])]
                                         [:=> nd [:=> (conj-f (conj-f cx cy) neq)
                                                  [:not (eq-elem ex ey)]]]))})))))

(defn- value-elem-type
  "Plain element type of a non-union symbolic value e, or nil when unknown."
  [e]
  (when (and (map? e) (not (:union e)))
    (cond (contains? e :int) 'Int
          (contains? e :bool) 'Bool
          (and (contains? e :const) (:ctype e))
          ({:keyword 'Keyword :string 'String :char 'Char :symbol 'Symbol} (:ctype e)))))

(defn- scalar-supertype [pt]
  (cond
    (contains? '#{Int Nat} pt) 'Int
    (and (seq? pt) (= 'Or (first pt)) (next pt) (every? integer? (rest pt))) 'Int
    (= 'Bool pt) 'Bool
    (contains? '#{Keyword String Char Symbol} pt) pt
    (and (seq? pt) (= 'Or (first pt)) (next pt) (every? keyword? (rest pt))) 'Keyword
    (and (seq? pt) (= 'Or (first pt)) (next pt) (every? string? (rest pt))) 'String))

(defn- compatible-non-scalar? [st pt et extras]
  (and (not= 'Nat pt)
       (not (and (seq? pt) (= 'Or (first pt))))
       (let [lt (loose-type et)]
         (every? #(of-shape? st % lt) extras))))

(defn- widen-elem-type
  "Element type covering declared type et and every extra symbolic value in
  extras: returns et unchanged when extras is empty, else widens to a plain
  supertype covering both et and every element of extras, or gives up."
  [st et extras]
  (if (empty? extras)
    et
    (let [pt (plain-type et)
          base-t (scalar-supertype pt)]
      (cond
        (and base-t (every? #(= base-t (value-elem-type %)) extras)) base-t
        (compatible-non-scalar? st pt et extras) (loose-type et)
        :else (give-up! "view over a collection with updated elements of incompatible type")))))

(defn- view-key-type
  "Key type for indexing into view v's source, widening across active :amap
  stores so keys outside the base map's declared type are not excluded."
  [st v]
  (let [src (:src (:view v))]
    (if (:amap src)
      (let [am (:amap src)]
        (widen-elem-type st (:kt am) (mapv second (live-stores am))))
      (second (view-base v)))))

(defn- distinct-pair-facts!
  "Record the pairwise-distinctness axioms for nd = (= c-dist c-all) on view v,
  according to polarity: :pos needs only the holding side, :neg (with hyps)
  needs only the failing side, and :both emits both."
  [st mk v nd]
  (let [pol (read-pol! st)
        need-fail? (and (not= :pos pol) (not (contains? (get-in @st [:distinct-emitted mk]) :fail)))
        need-hold? (and (not (and (= :neg pol) (:has-hyps @st)))
                        (not (contains? (get-in @st [:distinct-emitted mk]) :hold)))]
    (when (or need-fail? need-hold?)
      (let [[base _] (view-base v)
            kt (view-key-type st v)
            ctx {:base base :kt kt :src (:src (:view v))
                 :extras (view-extra st v)
                 :eq-elem (fn [x y] (as-= #(same-equal st x y)))}]
        (when need-fail?
          (swap! st update-in [:distinct-emitted mk] (fnil conj #{}) :fail)
          (distinct-fail-side! st v nd ctx))
        (when need-hold?
          (swap! st update-in [:distinct-emitted mk] (fnil conj #{}) :hold)
          (distinct-hold-side! st v nd ctx))))))

(defn- distinct-count*
  [st v]
  (let [mk (distinct-memo-key v)
        [c-dist nd]
        (or (get-in @st [:distinct-counts mk])
            (let [c-all (with-pol st :both #(base-view-count st v))
                  c-dist (fresh! st :int)
                  nd (define! st :bool [:= c-dist c-all])]
              (swap! st #(-> %
                             (assoc-in [:distinct-counts mk] [c-dist nd])
                             (update :defs conj-all [[:<= 0 c-dist]
                                                     [:<= c-dist c-all]
                                                     [:=> [:> c-all 0] [:<= 1 c-dist]]])))
              [c-dist nd]))]
    (distinct-pair-facts! st mk v nd)
    c-dist))

(defn- distinct-count
  "(count (distinct v)) for view v without a :distinct step: bounded by 0 and
  (count v), at least 1 when v is non-empty, and equal to (count v) iff v's
  elements are pairwise distinct.  It is kept for the view and read again on
  other paths, so it is worked out on none."
  [st v]
  (if (already-distinct-view? v)
    (base-view-count st v)
    (off-path st #(distinct-count* st v))))

(defn- distinct-view-count
  "(count v) where v has one or more :distinct steps."
  [st v]
  (let [steps (:steps (:view v))
        idx (last (keep-indexed (fn [i s] (when (= :distinct (first s)) i)) steps))
        before (subvec (vec steps) 0 idx)
        after (subvec (vec steps) (inc idx))
        base-steps (filterv #(not= :distinct (first %)) before)]
    (cond
      (every? #(= :map (first %)) after)
      (distinct-count st (assoc-in v [:view :steps] base-steps))
      (every? #(= :filter (first %)) after)
      (distinct-count st (assoc-in v [:view :steps] (into base-steps after)))
      :else (give-up! "count of distinct followed by map and filter"))))

(defn view-agg
  "The count (kind :count) or the sum (:sum) of view v's elements.

  Over a map of unknown size: the aggregate over the map it was changed
  from, an uninterpreted fn of that map and of what the view's fns close
  over, plus at each key the map stores what the element there adds now
  less what it added before, each key once (a newer store at an equal key
  shadows an older one).  A count is never negative, and at least 1 where
  a key the formula reads is kept.

  Over a vector of unknown length: prefix aggregates of its base, P(0) = 0
  and P(j+1) = P(j) plus what index j adds, the latter at each index the
  formula reads; a slice is P(off+len) - P(off), and the known elements
  after it add their own."
  [st v kind]
  (when (= :sum kind)
    ;; every element is to be an integer, read or not
    (doseq [[c e] (anywhere st v false)] (contribution kind c e)))
  (if (some #(= :distinct (first %)) (:steps (:view v)))
    (if (= :count kind)
      (distinct-view-count st v)
      (give-up! "sum over distinct elements of unknown length"))
  (let [src (:src (:view v))
        proj (:proj (:view v))
        ;; a fn of unknown identity -- one closing over a fn -- gets an
        ;; aggregate of its own, related to no other
        [id captured] (or (view-sig v) [[:unknown (:n (swap! st update :n inc))] []])
        agg-id [proj id]]
    (if (:amap src)
      (let [{:keys [base stores]} (:amap src)
            base-view (assoc-in v [:view :src] (assoc-in src [:amap :stores] []))
            args (into (vec (:args base)) captured)
            cB (into [:app (uf! st base [kind agg-id] :fn (count args))] args)
            ks (vec (distinct (map second (reverse stores))))
            add (fn [view k] (let [[c e] (view-at st view k)] (contribution kind c e)))
            deltas (for [i (range (count ks))
                         :let [k (nth ks i)
                               fresh (reduce conj-f true (for [j (range i)] [:not (same-key st k (nth ks j))]))]]
                     [:ite fresh [:- (add v k) (add base-view k)] 0])]
        (when (= :count kind)
          (swap! st #(-> % (update :defs conj [:<= 0 cB])
                         (update :counts (fnil conj []) {:c cB :view base-view}))))
        (agree! st {:kind kind :base base :sig [agg-id captured] :at (fn [_] [cB])
                    :adds (fn [k] (add base-view k)) :kt (:kt (:amap src))})
        (fold (into [:+ cB] deltas)))
      (let [{:keys [base off len sfx]} (:seqv src)
            steps (:steps (:view v))
            args (into (vec (:args base)) captured)
            P (fn [j] (into [:app (uf! st base [:prefix kind agg-id] :fn (inc (count args)))] (conj args j)))
            add (fn [e] (let [[c e] (run-steps st steps true e)] (contribution kind c e)))]
        (swap! st #(-> % (update :defs conj [:= (P 0) 0])
                       (update :prefixes (fnil conj []) {:base base :fact (fn [j] [:= (P [:+ j 1]) [:+ (P j) (add (seq-elem st src j))]])})
                       ;; where the slice starts: its first element's share
                       (update-in [:ground (:id base) (:args base)] (fnil conj []) {:int off})))
        (agree! st {:kind kind :base base :sig [agg-id captured] :at P :points [off [:+ off len]]
                    :adds (fn [i] (add (seq-elem st src (:int i)))) :kt 'Int})
        (fold (into [:+ [:- (P [:+ off len]) (P off)]] (map add sfx))))))))

(defn view-count [st v] (view-agg st v :count))

(defn- seqv-writes-compatible? [st et writes]
  (let [lt (loose-type et)]
    (every? (fn [[g _ wv]]
              (or (false? g)
                  (if (true? g)
                    (of-shape? st wv lt)
                    (on-path st g #(of-shape? st wv lt)))))
            writes)))

(defn- seqv-view-elem-type [st s]
  (let [et (widen-elem-type st (:et s) (:sfx s))]
    (when (and (seq (:writes s)) (not (seqv-writes-compatible? st et (:writes s))))
      (give-up! "view over a collection with updated elements of incompatible type"))
    et))

(defn- infer-view-type
  "The writ element type of view v, for building a sorted :seqv template."
  [st v src-kt]
  (let [{:keys [src proj steps]} (:view v)]
    (if (every? #(contains? #{:filter :distinct} (first %)) steps)
      (cond (:seqv src) (seqv-view-elem-type st (:seqv src))
            (:range src) 'Int
            (:amap src) (let [am (:amap src)
                              stores (live-stores am)]
                          (case proj
                            :keys src-kt
                            :vals (widen-elem-type st (:vt am) (mapv #(nth % 3) stores))
                            :entries (list :writ.prove.symbolic.unbounded/entry src-kt
                                           (widen-elem-type st (:vt am) (mapv #(nth % 3) stores))))))
      (let [g (:gen @st 0)
            [_ e] (try (swap! st assoc :gen (inc max-gen))
                       (view-at st v (witness-key st src-kt))
                       (finally (swap! st assoc :gen g)))
            et (or (value-elem-type e)
                   (give-up! "sort over a view whose element type is not known"))]
        (when-not (every? #(= et (value-elem-type (second %))) (view-extra st v))
          (give-up! "sort over a view with appended elements of incompatible type"))
        et))))

(defn- sort-key-of [st keyfn e]
  (let [k (if keyfn (apply-fn st keyfn [e]) e)]
    (when-not (and (map? k) (contains? k :int))
      (give-up! "sort on keys that are not integers"))
    (:int k)))

(defn- check-sort-key!
  "Verify keyfn yields integer keys on view v, and under :total record any throw
  at a fresh witness or suffix element."
  [st v keyfn src-kt]
  (let [g (:gen @st 0)]
    (try
      (swap! st assoc :gen (inc max-gen))
      (let [[cw ew] (view-at st v (witness-key st src-kt))]
        (if (:total @st)
          (on-path st cw #(guarded st (fn [e] (sort-key-of st keyfn e)) ew))
          (sort-key-of st keyfn ew)))
      (doseq [[ce ee] (view-extra st v)]
        (if (:total @st)
          (on-path st ce #(guarded st (fn [e] (sort-key-of st keyfn e)) ee))
          (sort-key-of st keyfn ee)))
      (finally (swap! st assoc :gen g)))))

(defn- sorted-view-count [st v]
  (let [{:keys [src steps]} (:view v)]
    (cond (and (:range src) (empty? steps)) [:max 0 [:- (second (:range src)) (first (:range src))]]
          (some #(= :distinct (first %)) steps) (view-agg st v :count)
          :else (base-view-count st v))))

(defn- sorted-view-facts!
  "Register sortedness (:pair-quants), forward membership (:prefixes), and
  backward membership (:key-steps + suffix positions) for sorted :seqv y of v."
  [st v {:keys [keyfn y base len strict? src-kt]}]
  (let [[src-base _] (view-base v)
        extras (view-extra st v)
        cmp (if strict? :< :<=)
        k-of (fn [e] (sort-key-of st keyfn e))
        fwd (fn [i]
              (let [k (template st base [:sort-src] src-kt [i])
                    [ck ek] (view-at st v k)
                    yi (seq-elem st y i)
                    in-base (conj-f ck (as-= #(same-equal st yi ek)))
                    in-sfx (for [[cs es] extras] (conj-f cs (as-= #(same-equal st yi es))))]
                [:=> [:and [:<= 0 i] [:< i len]] (into [:or in-base] in-sfx)]))
        bwd (fn [k]
              (when-let [ks (key-terms st k src-kt)]
                (let [[ck ek] (view-at st v k)
                      p (into [:app (uf! st base [:sort-pos] :fn (count ks))] ks)]
                  [:=> ck [:and [:<= 0 p] [:< p len] (as-= #(same-equal st (seq-elem st y p) ek))]])))
        sfx-facts (for [[cs es] extras
                        :let [p (fresh! st :int)]]
                    [:=> cs [:and [:<= 0 p] [:< p len] (as-= #(same-equal st (seq-elem st y p) es))]])]
    (swap! st #(-> %
                   (update :defs conj-all sfx-facts)
                   (update :prefixes (fnil conj []) {:base base :fact (with-same fwd)})
                   (update :key-steps (fnil conj []) {:base src-base :src (:src (:view v)) :fact (with-same bwd)})
                   (update :pair-quants (fnil conj [])
                           {:base base :src y :gen (:gen % 0)
                            :at-pair (fn [ix iy]
                                       (let [i (:int ix) j (:int iy)
                                             ki (k-of (seq-elem st y i))
                                             kj (k-of (seq-elem st y j))]
                                         [:and [:=> [:and [:<= 0 i] [:< i j] [:< j len]] [cmp ki kj]]
                                               [:=> [:and [:<= 0 j] [:< j i] [:< i len]] [cmp kj ki]]]))})))))

(defn sorted-view
  "(sort v) (keyfn nil) or (sort-by keyfn v) for view v of unknown size:
  a fresh :seqv of the same count, ordered by keyfn, with forward and backward
  membership connecting its elements to v.  Memoized so two sorts of the same
  view and keyfn return the same :seqv."
  [st keyfn v]
  (let [src-kt (view-key-type st v)
        et (infer-view-type st v src-kt)
        _ (give-up-on-nan! et)
        _ (check-sort-key! st v keyfn src-kt)
        vs (view-sig v)
        ks (if keyfn (fn-sig keyfn) :id)
        mk (when (and vs ks)
             [(let [s (:src (:view v))] (if (:seqv s) (update s :seqv dissoc :kind) s))
              (:proj (:view v)) vs ks])]
    (or (when mk (get-in @st [:sorted mk]))
        ;; kept for the view and read again on other paths: worked out on none
        (off-path st
          (fn []
            (let [n (with-pol st :both #(sorted-view-count st v))
                  b {:id (symbol (str "%sort" (:n (swap! st update :n inc)))) :args []}
                  strict? (and (nil? keyfn) (already-distinct-view? v))
                  y {:seqv (cond-> {:base b :off 0 :len n :sfx [] :kind :seq :et et}
                             (already-distinct-view? v) (assoc :distinct true))}]
              (sorted-view-facts! st v {:keyfn keyfn :y y :base b :len n :strict? strict? :src-kt src-kt})
              (when mk (swap! st assoc-in [:sorted mk] y))
              y))))))
