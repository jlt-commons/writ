(ns writ.prove.symbolic.signature
  "Which fn a fn value is: its code, with parameters renamed by
  position, and the terms it closes over.  Two views whose fns have one
  signature share one uninterpreted aggregate."
  (:require [writ.prove.term :as t :refer [head]]
            [writ.prove.symbolic.value :refer [set-flags one-if]]))

(declare sig-parts)

(defn- canon
  "Term t with each fn's parameters renamed by position and depth, so two
  copies of one fn literal, #(pos? %) read twice, are one term."
  [t]
  ((fn walk [t depth]
     (cond
       (and (vector? t) (= :fn (head t)))
       (let [[_ ps body] t
             qs (mapv #(symbol (str "%" depth "_" %)) (range (count ps)))]
         [:fn qs (walk (t/subst body (zipmap ps qs)) (inc depth))])
       (and (vector? t) (not= :lit (head t))) (mapv #(walk % depth) t)
       :else t))
   t 0))

(defn- combine-signatures
  "Combine a sequence of `[key terms]` signature parts into `[keys flat-terms]`,
  or nil when any part is nil."
  [ps]
  (when (every? some? ps)
    [(mapv first ps) (vec (mapcat second ps))]))

(defn- sig-entries [es]
  (combine-signatures
   (for [[p k x] es]
     (let [kp (sig-parts k) xp (sig-parts x)]
       (when (and kp xp)
         [[(first kp) (first xp)]
          (into [(one-if p)] (concat (second kp) (second xp)))])))))

(defn- sig-stores [stores]
  (combine-signatures
   (for [[g k p w] stores]
     (let [kp (sig-parts k) wp (sig-parts w)]
       (when (and kp wp)
         [[(first kp) (first wp)]
          (into [(one-if g) (one-if p)] (concat (second kp) (second wp)))])))))

(defn- sig-writes [writes]
  (combine-signatures
   (for [[g k w] writes]
     (when-let [wp (sig-parts w)]
       [(first wp) (into [(one-if g) k] (second wp))]))))

(defn- sig-seqv [{:keys [base off len sfx writes kind]}]
  (when-let [[ks ts] (combine-signatures (map sig-parts sfx))]
    (let [prefix (conj (vec (:args base)) off len)]
      (if (seq writes)
        (when-let [[wks wts] (sig-writes writes)]
          [[:seqv (:id base) kind ks wks] (into prefix (concat ts wts))])
        [[:seqv (:id base) kind ks] (into prefix ts)]))))

(defn- sig-guarded [gvs]
  (combine-signatures
   (for [[g x] gvs]
     (when-let [xp (sig-parts x)]
       [(first xp) (into [(one-if g)] (second xp))]))))

(defn- sig-set [s]
  (let [flags (set-flags s)]
    (cond
      (:elems s) (when-let [[ks ts] (sig-guarded (:elems s))]
                   [[:set-elems flags ks] ts])
      (:pred s) [[:set-pred flags (:pred s)] []]
      (:interval s) [[:set-interval flags] (vec (:interval s))]
      :else nil)))

(defn sig-parts
  "[shape-key terms] of symbolic value v, for identifying a fn's closed-over
  values in aggregates: two values with the same shape-key and equal integer
  terms represent equal Clojure values.  nil when v holds something opaque
  to this (such as a fn value)."
  [v]
  (cond
    (contains? v :int) [:int [(:int v)]]
    (contains? v :const) [[:const (:ctype v)] [(:const v)]]
    (contains? v :bool) [:bool [(one-if (:bool v))]]
    (:nil v) [:nil []]
    (contains? v :opaque) [:opaque [(:opaque v)]]
    (:vec v) (when-let [[ks ts] (combine-signatures (map sig-parts (:vec v)))]
               [[:vec (:kind v) (boolean (:entry v)) ks] ts])
    (:map v) (when-let [[ks ts] (sig-entries (:map v))] [[:map (:rest v) ks] ts])
    (:amap v) (let [{:keys [base stores]} (:amap v)]
                (when-let [[ks ts] (sig-stores stores)]
                  [[:amap (:id base) ks] (into (vec (:args base)) ts)]))
    (:seqv v) (sig-seqv (:seqv v))
    (:set v) (sig-set (:set v))
    (:union v) (when-let [[ks ts] (sig-guarded (:union v))] [[:union ks] ts])
    :else nil))

(defn fn-sig
  "[id captured-terms] of fn value f: which fn it is -- a core or spec fn
  by name, a literal by its code, a set or a keyword used as a fn, a
  negation or composition of such -- and the integer terms of the values
  it closes over; nil when that is unknown."
  [f]
  (cond
    (:named f) [(:named f) []]
    (:term f) (when-let [[ks ts] (combine-signatures (map sig-parts (vals (:env f))))]
                [[(canon (:term f)) (keys (:env f)) ks] ts])
    (:derived f) (let [[op & parts] (:derived f)]
                   (when-let [[ks ts] (combine-signatures (map fn-sig parts))]
                     [(into [op] ks) ts]))
    (and (:set f) (:elems (:set f)) (every? (comp true? first) (:elems (:set f))))
    (when-let [[ks ts] (combine-signatures (map (comp sig-parts second) (:elems (:set f))))]
      [[:set ks] ts])
    (and (contains? f :const) (= :keyword (:ctype f)) (integer? (:const f))) [[:keyword (:const f)] []]
    :else nil))

(defn view-sig
  "[id captured-terms]: what a view's filters and maps are, as fn-sig says
  of each, or nil when one is unknown."
  [v]
  (combine-signatures
   (for [[kind f] (:steps (:view v))]
     (if (= :distinct kind)
       [[:distinct] []]
       (when-let [[id ts] (fn-sig f)] [[kind id] ts])))))
