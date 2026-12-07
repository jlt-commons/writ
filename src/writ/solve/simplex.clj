(ns writ.solve.simplex
  "Feasibility of linear inequalities over the rationals, by the general
  simplex of Dutertre and de Moura.

  Each inequality a.x <= c bounds a variable: x itself when a is a single
  unit coefficient, otherwise a slack s = a.x, one per distinct form up to
  sign.  Inside the tableau a variable is its number, the order it was
  first met in, so rows, values and bounds are keyed by integers; the
  variables themselves come back only in a model.  The tableau keeps the basic variables as linear combinations of
  the nonbasic ones; nonbasic variables always sit within their bounds,
  and a basic variable out of its bounds is pivoted back, choosing
  variables by Bland's rule so the search ends.

  When a basic variable cannot be brought back, its row names the bounds
  that stop it, and those bounds, weighted by the row's coefficients, sum
  to 0 <= a negative constant: a Farkas certificate over the literals the
  bounds came from.  Everything is exact: Clojure's ratios.")

(defn- floor-rat [v]
  (if (integer? v) v (let [n (numerator v) d (denominator v)] (quot (- n (mod n d)) d))))

(defn floor-value [v] (floor-rat v))

(defn- neg-form [a] (into {} (map (fn [[x k]] [x (- k)])) a))

(defn- form
  "What literal l, [:le a c], bounds, worked out once in a search: {:x x
  :k k} for a single variable of unit coefficient k, else {:a a :n -a :sa
  [:slack a] :sn [:slack -a]}, the same objects at every check, so the
  tableau's maps hash them once.  :forms, shared by every tableau of the
  search, holds them."
  [st [_ a _ :as l]]
  (let [memo (:forms st)]
    (or (get @memo l)
        (let [f (if (and (= 1 (count a)) (#{1 -1} (val (first a))))
                  (let [[x k] (first a)] {:x x :k k})
                  (let [n (neg-form a)] {:a a :n n :sa [:slack a] :sn [:slack n]}))]
          (vswap! memo assoc l f)
          f))))

(defn- bound-of
  "The variable literal l bounds, the side, and the bound's value."
  [st [_ _ c :as l]]
  (let [f (form st l)]
    (if-let [x (:x f)]
      (if (= 1 (:k f)) [x :hi c] [x :lo (- c)])
      (if (contains? (:slacks st) (:n f))
        [(:sn f) :lo (- c)]
        [(:sa f) :hi c]))))

(defn- tighter? [side v old] (or (nil? old) (if (= side :hi) (< v (first old)) (> v (first old)))))

(defn- value [st x] (get (:val st) x 0))

(defn- violation [st x]
  (let [v (value st x) lo (get-in st [:bounds x :lo]) hi (get-in st [:bounds x :hi])]
    (cond (and lo (< v (first lo))) :lo
          (and hi (> v (first hi))) :hi)))

(defn- pivot-and-update
  "Set basic xi to v by moving nonbasic xj, then swap their roles.  [st
  moved]: the tableau, and the basic variables whose rows held xj, xi
  among them -- the ones whose values moved.  Only those rows change."
  [st xi xj v]
  (let [rows (:rows st)
        row (rows xi)
        a (row xj)
        theta (/ (- v (value st xi)) a)
        new-row (reduce-kv (fn [m k c] (if (= k xj) m (assoc m k (- (/ c a))))) {xi (/ 1 a)} row)
        others (dissoc rows xi)
        [rows vals moved]
        (reduce-kv (fn [[rows vals moved :as acc] k r]
                     (if-let [c (r xj)]
                       [(assoc rows k (reduce-kv (fn [m y d] (let [s (+ (get m y 0) (* c d))]
                                                               (if (zero? s) (dissoc m y) (assoc m y s))))
                                                 (dissoc r xj) new-row))
                        (assoc vals k (+ (get vals k 0) (* c theta)))
                        (conj moved k)]
                       acc))
                   [others (:val st) [xi]] others)
        vals (-> vals (assoc xi v) (assoc xj (+ (value st xj) theta)))]
    [(assoc st :rows (assoc rows xj new-row) :val vals) moved]))

(defn- explain
  "The Farkas multipliers for basic x stuck below (side :lo) or above its bound."
  [st x side]
  (let [other {:lo :hi :hi :lo}
        lit (fn [y s] (second (get-in st [:bounds y s])))]
    (into [[(lit x side) 1]]
          (for [[y a] (get-in st [:rows x])]
            (if (pos? a)
              [(lit y (other side)) a]
              [(lit y side) (- a)])))))

(defn- register [st x]
  (if (contains? (:idx st) x) st (assoc-in st [:idx x] (count (:idx st)))))

(defn- id [st x] (get (:idx st) x))

(defn- row-of
  "Linear form a written over the nonbasic variables of the tableau."
  [st a]
  (reduce-kv (fn [m x k]
               (let [y (id st x)]
               (if-let [r (get-in st [:rows y])]
                 (reduce-kv (fn [m z d] (let [v (+ (get m z 0) (* k d))] (if (zero? v) (dissoc m z) (assoc m z v))))
                            m r)
                 (let [v (+ (get m y 0) k)] (if (zero? v) (dissoc m y) (assoc m y v))))))
             {} a))

(defn- assert-lit
  "The tableau with literal l's bound added: a new variable is nonbasic at
  0, a new slack a basic row over the nonbasic variables."
  [st [_ a _ :as l]]
  (let [f (form st l)
        st (reduce register st (keys a))
        st (if (and (:a f) (not (contains? (:slacks st) (:a f))) (not (contains? (:slacks st) (:n f))))
             (let [row (row-of st a)
                   st (register st (:sa f))
                   sx (id st (:sa f))]
               (-> st (update :slacks conj a) (assoc-in [:rows sx] row)
                   (assoc-in [:val sx] (reduce-kv (fn [t x k] (+ t (* k (get-in st [:val x] 0)))) 0 row))))
             st)
        [x side v] (bound-of st l)
        st (register st x)
        x (id st x)]
    (if (tighter? side v (get-in st [:bounds x side]))
      (-> st (assoc-in [:bounds x side] [v l]) (update ::touched (fnil conj #{}) x))
      st)))

(defn- repair-nonbasic
  "Move each nonbasic variable of xs out of bounds to the bound it breaks,
  and the basic variables with it.  [st moved]: the basic variables whose
  values changed."
  [st xs]
  (reduce (fn [[st moved] x]
            (if (contains? (:rows st) x)
              [st moved]
              (let [v (value st x)
                    {:keys [lo hi]} (get-in st [:bounds x])
                    target (cond (and lo (< v (first lo))) (first lo)
                                 (and hi (> v (first hi))) (first hi))]
                (if (nil? target)
                  [st moved]
                  (let [d (- target v)]
                    (reduce-kv (fn [[st moved] b r]
                                 (if-let [c (r x)]
                                   [(update-in st [:val b] (fnil + 0) (* c d)) (conj moved b)]
                                   [st moved]))
                               [(assoc-in st [:val x] target) moved] (:rows st)))))))
          [st #{}] xs))

(defn empty-tableau []
  {:slacks #{} :rows {} :bounds {} :idx {} :val {} :forms (volatile! {})})

(defn- bound-clash
  "The first of the touched variables whose lower bound is above its upper."
  [st touched]
  (first (sort (filter (fn [x] (let [{:keys [lo hi]} (get-in st [:bounds x])]
                                 (and lo hi (> (first lo) (first hi)))))
                       touched))))

(defn- sat-result
  "The result for feasible tableau st."
  [st]
  ;; the values, made when a caller wants them: most checks only
  ;; need to hear they are consistent
  {:sat (delay (into {} (for [[x i] (:idx st) :when (not (and (vector? x) (= :slack (first x))))]
                          [x (value st i)])))
   :tableau st})

(defn- entering
  "The nonbasic variable, first in order, that basic variable bad, out of
  its side bound, can pivot with, or nil."
  [st bad side]
  (let [;; below its lower bound it must rise, above its upper it must fall
        can? (fn [[y a]]
               (let [up (if (= side :lo) (pos? a) (neg? a))
                     b (get-in st [:bounds y (if up :hi :lo)])]
                 (or (nil? b) (if up (< (value st y) (first b)) (> (value st y) (first b))))))]
    (first (sort (map first (filter can? (get-in st [:rows bad])))))))

(defn- pivot-to-feasible
  "Pivot st until every basic variable is within its bounds, looking only
  at the candidates and what pivots move."
  [st candidates max-pivots]
  (loop [st st, candidates candidates, n 0]
    (when (> n max-pivots)
      (throw (ex-info "simplex pivot budget exhausted" {::budget true})))
    ;; the violated basic variable first in order (Bland's rule), among
    ;; the candidates: the rest are as the last feasible tableau left them
    (let [rows (:rows st)
          ;; the candidates out of bounds.  One within them stays so
          ;; until a pivot moves it, which makes it a candidate again,
          ;; so the rest are dropped
          open (into #{} (filter #(and (contains? rows %) (violation st %))) candidates)
          bad (when (seq open) (reduce min open))]
      (if-not bad
        (sat-result st)
        (let [side (violation st bad)
              target (first (get-in st [:bounds bad side]))
              y (entering st bad side)]
          (if y
            ;; the rows holding y move with it, and y, now basic, may
            ;; leave its own bounds
            (let [[st moved] (pivot-and-update st bad y target)]
              (recur st (-> open (disj bad) (conj y) (into moved)) (inc n)))
            {:conflict (explain st bad side)}))))))

(defn check
  "Are the literals [:le a c] satisfiable over the rationals?  {:sat
  values :tableau t} or {:conflict [[literal multiplier] ...]}.  Throws
  ::budget after max-pivots pivots.  Given a tableau a check of fewer of
  the literals ended with, it starts from there: only the new bounds need
  repairing."
  ([lits max-pivots] (check lits max-pivots nil))
  ([lits max-pivots from]
   ;; A tableau a check returned is feasible: every variable within its
   ;; bounds.  So only the variables the new literals bound, and the basic
   ;; ones those move, can be out of bounds now, and only they are looked at
   (let [base (or from (empty-tableau))
         asserted (or (:asserted base) #{})
         new (remove asserted lits)
         st (reduce assert-lit (dissoc base ::touched) new)
         touched (or (::touched st) #{})
         st (-> st (dissoc ::touched) (assoc :asserted (into asserted new)))
         clash (bound-clash st touched)]
     (if clash
       {:conflict [[(second (get-in st [:bounds clash :lo])) 1]
                   [(second (get-in st [:bounds clash :hi])) 1]]}
       (let [[st moved] (repair-nonbasic st (sort touched))]
         (pivot-to-feasible st (into moved touched) max-pivots))))))

(defn gomory
  "A Gomory cut for a satisfied tableau whose basic variable x has a
  fractional value and a row of nonbasic variables all at a bound, as the
  Chvatal-Gomory multipliers [[literal k] ...] that derive it, or nil.

  Write each nonbasic y as its bound plus or minus a slack s >= 0, so
  x = v + sum a's; the literals saying s >= 0, weighted by the fractional
  parts of a', sum to an inequality with integer coefficients that the
  current point violates once its bound is rounded down."
  [{:keys [rows bounds val]}]
  (let [value #(get val % 0)
        frac #(- % (floor-rat %))]
    (first
     (for [[x row] (sort-by key rows)
           :when (not (integer? (value x)))
           :let [terms (for [[y a] row]
                         (let [{:keys [lo hi]} (get bounds y)]
                           (cond (and lo (= (value y) (first lo))) [(second lo) (frac a)]
                                 (and hi (= (value y) (first hi))) [(second hi) (frac (- a))])))]
           :when (every? some? terms)
           :let [terms (vec (remove (comp zero? second) terms))]
           :when (seq terms)]
       terms))))
