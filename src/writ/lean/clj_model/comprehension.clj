(ns writ.lean.clj-model.comprehension
  "`for` for the kernel model (writ.lean.clj-model.translate), rewritten before expansion
   into the map/filter/mapcat calls of the same lazy seq: a group's element runs its
   modifiers in source order (:let binds, :when skips it), the innermost group yields its
   body's value, an outer group concatenates the inner group's seq for each element, as
   Jolt's expansion does (its innermost group with no modifiers is that map call itself).
   `:while` ends a group early, which no op here does: refused.")

(defn- for-groups
  "The binding groups [pattern coll [[k v] …]] of `for`'s binding vector `bvec`."
  [form bvec refuse!]
  (when-not (and (vector? bvec) (seq bvec) (even? (count bvec))) (refuse! :unmodelled-form form))
  (reduce (fn [gs [k v]]
            (cond (not (keyword? k)) (conj gs [k v []])
                  (empty? gs) (refuse! :unmodelled-form form)
                  (#{:let :when} k) (update-in gs [(dec (count gs)) 2] conj [k v])
                  :else (refuse! :unmodelled-form form (str "a for modifier the model does not cover: " k))))
          [] (partition 2 bvec)))

(defn- for-chain
  "An element's modifiers `mods` in source order around `yield`; a skipped element is ()."
  [mods yield]
  (reduce (fn [inner [k v]] (if (= :let k) (list 'clojure.core/let v inner) (list 'if v inner '(quote ()))))
          yield (reverse mods)))

(defn- for-inner
  "The innermost group's seq: its body over the elements its modifiers keep."
  [[pat coll mods] body]
  (let [f (fn [b] (list 'clojure.core/fn [pat] b))]
    (cond (empty? mods) (list 'clojure.core/map (f body) coll)
          (every? #(= :when (first %)) mods)
          (list 'clojure.core/map (f body) (list 'clojure.core/filter (f (list* 'clojure.core/and (map second mods))) coll))
          :else (list 'clojure.core/mapcat (f (for-chain mods (list 'clojure.core/list body))) coll))))

(defn rewrite-for
  "`(for [bindings] body)` → the map/filter/mapcat form of the same seq. `refuse!` (the
   translator's) is called with a reason and the form where the model does not cover it."
  [form refuse!]
  (when-not (= 3 (count form)) (refuse! :unmodelled-form form))
  (let [gs (for-groups form (second form) refuse!)]
    (reduce (fn [inner [pat coll mods]]
              (list 'clojure.core/mapcat (list 'clojure.core/fn [pat] (for-chain mods inner)) coll))
            (for-inner (peek gs) (nth form 2))
            (rseq (pop gs)))))
