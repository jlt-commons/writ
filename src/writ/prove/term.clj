(ns writ.prove.term
  "The prover's terms, and their meaning as Clojure values.

  The value model follows Typed Clojure: nil and an empty collection are
  different values, and `seq` is the only way between them.  Every
  sequential value -- list, vector, cons, lazy seq -- is one term,
  [:sq E], since the ops the prover models treat them alike, = among
  them.  A third part says its kind when that is known, for the ops that
  tell them apart (vector?, str): [:sq E :vector] is a vector, [:sq E
  :seq] a sequential that is not one, and [:sq E] either.  A rule that
  reads only the elements matches all three; what it builds has no kind.

    [:nil]                 nil
    [:lit v]               a number, string, keyword, char or boolean
    [:sq E]                a sequential value with elements E
    [:sq E k]              one of kind k, :vector or :seq
    [:enil]                no elements
    [:econs h E]           h, then E
    [:eapp E1 E2]          E1's elements, then E2's
    [:elems v]             the elements of value v (nil has none)
    [:call f a ...]        a clojure.core fn applied
    [:app f a ...]         a fn of the target or the spec applied
    [:fn [p ...] body]     a fn value
    [:cfn f]               the clojure.core fn f, as a value
    [:dfn f]               the target's or the spec's fn f, as a value
    [:ap f a ...]          a fn value applied
    [:if c a b]            Clojure's if: b when c is nil or false
    [:lin c [[t k] ...]]   the integer c + k*t + ...
    [:le d]                0 <= d, for an integer d
    [:ieq d]               d = 0, for an integer d
    [:bottom]              a term that throws
    sym                    a variable

  `evaluate` gives a term its meaning by running it: the rewrite rules are
  checked against it, so each one agrees with the runtime.")

(def tnil [:nil])
(def enil [:enil])

(defn lit [v] (if (nil? v) tnil [:lit v]))

(defn head [t] (when (vector? t) (first t)))

(defn- nan? [x] (and (float? x) (Double/isNaN x)))

(defn strict
  "b, once a has run: how the prover keeps that a binding or a statement
  is evaluated whether or not its value is used."
  [_ b]
  b)

(declare same)

(defn- same-maps?
  "same of two maps: as many entries, each of a's at a key of b, by lookup or, where no
  lookup finds it, by same, with a value the same as its own."
  [a b]
  (and (= (count a) (count b))
       (every? (fn [[k v]] (or (and (contains? b k) (same v (get b k)))
                               (boolean (some (fn [[k2 v2]] (and (same k k2) (same v v2))) b))))
               a)))

(defn- same-sets?
  "same of two sets: as many elements, each of a's in b, by lookup or by same."
  [a b]
  (and (= (count a) (count b))
       (every? (fn [x] (or (contains? b x) (boolean (some #(same x %) b)))) a)))

(defn same
  "Clojure's =, but with NaN the same as NaN, at any depth: so every value
  is the same as itself, which = does not promise.  Sequentials compare
  element by element, maps by their keys and the values at them, sets by
  their elements; 1 is still not the same as 1.0.  A key or element is
  looked up first, and sought among the other's by same where no lookup
  finds it: no lookup finds a NaN, or a key holding one."
  [a b]
  (cond
    (and (nan? a) (nan? b)) true
    (and (sequential? a) (sequential? b))
    (loop [xs (seq a), ys (seq b)]
      (cond (and (nil? xs) (nil? ys)) true
            (or (nil? xs) (nil? ys)) false
            (same (first xs) (first ys)) (recur (next xs) (next ys))
            :else false))
    (and (map? a) (map? b)) (same-maps? a b)
    (and (set? a) (set? b)) (same-sets? a b)
    :else (= a b)))

(defn closed?
  "writ.spec/closed?, as the prover reads it: is v a map with no keys but
  those of set ks?  A Closed record's refinement says so of its value."
  [v ks]
  (and (map? v) (every? #(contains? ks %) (keys v))))

(defn lit? [t] (= :lit (head t)))

(defn int-lit? [t] (and (lit? t) (integer? (second t))))

(defn elems-of [xs] (reduce (fn [e x] [:econs x e]) enil (reverse xs)))

(defn seq-term
  "The sequential term of elements xs, of kind k (:vector or :seq) when
  given."
  ([xs] [:sq (elems-of xs)])
  ([xs k] [:sq (elems-of xs) k]))

(defn sq-kind
  "The kind of sequential term t, :vector or :seq, or nil when it is not
  known or t is no sequential term."
  [t]
  (when (= :sq (head t)) (nth t 2 nil)))

(defn elems-list
  "The elements of e, a chain of :econs ending in :enil, as a vector; nil
  for any other shape."
  [e]
  (loop [e e, out []]
    (case (head e)
      :enil out
      :econs (recur (nth e 2) (conj out (nth e 1)))
      nil)))

(declare sort-printed)

(defn value->term
  "The term for a Clojure value: nil, a literal, or a sequential, map or set of them."
  [v]
  (cond
    (nil? v) tnil
    (vector? v) (seq-term (map value->term v) :vector)
    ;; a map is the map built from its entries in the order it holds them:
    ;; on Jolt a map literal, or one assoc'd onto, keeps them in the order
    ;; they went in (an array map), and hash-map's are in hash order, so a
    ;; map's own order is how it was built (writ.prove.rewrite.maps)
    (map? v) (into [:call (if (instance? clojure.lang.PersistentHashMap v) 'hash-map 'array-map)]
                   (mapcat (fn [[k x]] [(value->term k) (value->term x)]) v))
    (sequential? v) (seq-term (map value->term v) :seq)
    ;; a set is the set built from its elements, in the order they print
    (set? v) (into [:call 'hash-set] (map value->term (sort-printed v)))
    :else [:lit v]))

(defn sort-printed
  "xs in the order they print, or (kf x) prints: terms have no order of
  their own, and this one is the same on every run.  Each is printed once;
  sort-by with pr-str prints both sides of every comparison."
  ([xs] (sort-printed identity xs))
  ([kf xs] (if (next xs)
             (map peek (sort-by first (map (fn [x] [(pr-str (kf x)) x]) xs)))
             ;; one, or none, is in order: nothing to print
             (or (seq xs) ()))))

(defn var? [t] (symbol? t))

(defn vars
  "The free variables of a term."
  [t]
  (cond
    (symbol? t) #{t}
    (not (vector? t)) #{}
    :else
    (let [seen (java.util.IdentityHashMap.)]
      (letfn [(go [x]
                (cond
                  (symbol? x) #{x}
                  (not (vector? x)) #{}
                  (.containsKey seen x) (.get seen x)
                  :else
                  (let [r (case (first x)
                            :fn (apply disj (go (nth x 2)) (nth x 1))
                            :lin (into #{} (mapcat (fn [[a _]] (go a))) (nth x 2))
                            (:lit :cfn :dfn) #{}
                            ;; a call's head is the name of a fn, not a variable
                            (:call :app) (into #{} (mapcat go) (drop 2 x))
                            (into #{} (mapcat go) (rest x)))]
                    (.put seen x r)
                    r)))]
        (go t)))))

(defn subst
  "Replace variables by terms: m is sym -> term.  A fn's own parameters
  hide the outer binding, and are renamed when a substituted term
  mentions them, so its variables are not captured.  A quoted symbol is
  data, not a variable."
  [t m]
  (cond
    (symbol? t) (get m t t)
    (not (vector? t)) t
    (contains? #{:lit :nil :enil :bottom :cfn :dfn} (head t)) t
    (= :fn (head t)) (let [[_ ps body] t
                           m* (apply dissoc m ps)
                           free (into #{} (comp (filter #(contains? (vars body) (key %)))
                                                (mapcat (comp vars val)))
                                      m*)
                           ren (into {} (keep (fn [p] (when (contains? free p)
                                                         [p (gensym (str (name p) "%"))])))
                                     ps)]
                       [:fn (mapv #(get ren % %) ps) (subst body (merge m* ren))])
    (= :lin (head t)) (let [[_ c pairs] t]
                        [:lin c (mapv (fn [[a k]] [(subst a m) k]) pairs)])
    (contains? #{:call :app} (head t)) (into [(first t) (second t)] (map #(subst % m)) (drop 2 t))
    ;; a vector literal's :vector mark rides along
    :else (with-meta (into [(first t)] (map #(subst % m)) (rest t)) (meta t))))

(defn subterms [t]
  (tree-seq (fn [x] (and (vector? x) (not (lit? x)) (not (contains? #{:cfn :dfn} (head x)))))
            (fn [x] (case (head x)
                      :lin (map first (nth x 2))
                      (:call :app) (drop 2 x)
                      (rest x)))
            t))

;; --- meaning ---------------------------------------------------------------

(declare evaluate)

(defn- eval-elems
  "The elements e stands for, as a lazy seq: nothing is computed, an
  element included, until its place is reached, so a seq term is no less
  lazy than the seq it stands for -- (cons nil (filter odd? [##NaN])) is a
  value until it is realised, and so is its term."
  [e env res]
  (lazy-seq
    (case (head e)
      :enil nil
      :econs (cons (evaluate (nth e 1) env res) (eval-elems (nth e 2) env res))
      :eapp (concat (eval-elems (nth e 1) env res) (eval-elems (nth e 2) env res))
      :elems (seq (evaluate (nth e 1) env res))
      (if (symbol? e) (seq (get env e)) (throw (ex-info "not elements" {:term e}))))))

(defn- eval-node
  "Run a term that is a node, not a symbol or a constant."
  [t env res]
  (let [ev #(evaluate % env res)]
    (case (head t)
      :nil nil
      :lit (second t)
      ;; a vector is built at once, as a vector literal is; any other
      ;; sequential is as lazy as a seq can be
      :sq (let [xs (eval-elems (second t) env res)]
            (if (= :vector (nth t 2 nil)) (vec xs) xs))
      (:enil :econs :eapp :elems) (eval-elems t env res)
      ;; a qualified head is writ's own, same
      :call (apply @(resolve (if (namespace (second t)) (second t) (symbol "clojure.core" (name (second t)))))
                   (map ev (drop 2 t)))
      :app (apply @(res (second t)) (map ev (drop 2 t)))
      :fn (let [[_ ps body] t]
            (fn [& args] (evaluate body (merge env (zipmap ps args)) res)))
      :cfn @(resolve (symbol "clojure.core" (name (second t))))
      :dfn @(res (second t))
      :ap (apply (ev (second t)) (map ev (drop 2 t)))
      :if (if (ev (nth t 1)) (ev (nth t 2)) (ev (nth t 3)))
      :lin (reduce + (second t) (map (fn [[a k]] (* k (ev a))) (nth t 2)))
      :le (<= 0 (ev (second t)))
      :ieq (= 0 (ev (second t)))
      :bottom (throw (ex-info "bottom" {}))
      (throw (ex-info (str "unknown term " (pr-str t)) {})))))

(defn evaluate
  "Run a term.  env is sym -> value; resolve turns an :app name into a fn."
  ([t] (evaluate t {}))
  ([t env] (evaluate t env resolve))
  ([t env res]
   (cond
     (symbol? t) (if (contains? env t) (get env t)
                     (throw (ex-info (str "unbound " t) {})))
     (not (vector? t)) t
     :else (eval-node t env res))))

;; --- showing terms ---------------------------------------------------------

(declare show)

(defn- show-lin [c pairs]
  (let [pos (concat (for [[a k] pairs :when (pos? k)] (if (= 1 k) (show a) (list '* k (show a))))
                    (when (pos? c) [c]))
        neg (concat (for [[a k] pairs :when (neg? k)] (if (= -1 k) (show a) (list '* (- k) (show a))))
                    (when (neg? c) [(- c)]))
        side (fn [xs] (cond (empty? xs) 0 (= 1 (count xs)) (first xs) :else (apply list '+ xs)))]
    [(side pos) (side neg)]))

(def ^:dynamic *full-names*
  "When true, show names the target's and the spec's fns in full, so the
  form can be evaluated where they are not referred."
  false)

(defn- show-sq
  "A sequence term as a list, a concat when its tail is not empty."
  [t]
  (let [[xs tail] (loop [e (second t), xs []]
                    (if (= :econs (head e)) (recur (nth e 2) (conj xs (show (nth e 1)))) [xs e]))
        tail* (case (head tail)
                :enil nil
                :elems (show (second tail))
                :eapp (list 'concat (show [:sq (nth tail 1)]) (show [:sq (nth tail 2)]))
                tail)]
    (cond (and (nil? tail*) (= :vector (sq-kind t))) xs
          (nil? tail*) (apply list 'list xs)
          (= :vector (sq-kind t)) (list 'vec (if (empty? xs) tail* (list 'concat (apply list 'list xs) tail*)))
          (empty? xs) tail*
          :else (list 'concat (apply list 'list xs) tail*))))

(defn- show-sides
  "The positive and negative sides of a :le or :ieq term's difference."
  [t]
  (let [[_ c pairs] (let [d (second t)] (if (= :lin (head d)) d [:lin 0 [[d 1]]]))]
    (show-lin c pairs)))

(defn- show-node [t]
  (case (head t)
    :nil nil
    :lit (second t)
    :sq (show-sq t)
    :call (apply list (second t) (map show (drop 2 t)))
    :app (apply list (if *full-names* (second t) (symbol (name (second t)))) (map show (drop 2 t)))
    :fn (list 'fn (nth t 1) (show (nth t 2)))
    :cfn (second t)
    :dfn (if *full-names* (second t) (symbol (name (second t))))
    :ap (apply list (show (second t)) (map show (drop 2 t)))
    :if (list 'if (show (nth t 1)) (show (nth t 2)) (show (nth t 3)))
    :lin (let [[p n] (show-lin (second t) (nth t 2))]
           (if (= 0 n) p (list '- p n)))
    :le (let [[p n] (show-sides t)]
          (list '<= n p))
    :ieq (let [[p n] (show-sides t)]
           (list '= p n))
    t))

(defn show
  "A term as the Clojure form it stands for, for reports."
  [t]
  (cond
    (symbol? t) t
    (not (vector? t)) t
    :else (show-node t)))
