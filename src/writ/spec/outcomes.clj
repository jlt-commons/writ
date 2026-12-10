(ns writ.spec.outcomes
  "Outcomes no spec form mentions: once a spec declares a way a fn fails,
  its outcomes are its result type's constructors, and each one the fn
  returns must be named by a `fails`, a law or an ann of it, or nothing
  in the spec says when it comes back."
  (:require [writ.data :as dt]
            [writ.spec.gen :refer [draw]]
            [writ.spec.instrument :refer [unwrap! wrap!]]))

(defn- members
  "The types an (Or ...) is one of; any other type, itself."
  [t]
  (if (and (seq? t) (= 'Or (first t))) (mapcat members (rest t)) [t]))

(defn- data-ctors
  "data type name -> its constructors' keywords, for the spec's data types
  of no parameters."
  [e]
  (into {} (for [f (:data e)
                 :let [{:keys [name params ctors]} (dt/parse f)]
                 :when (empty? params)]
             [name (set (map keyword (keys ctors)))])))

(defn- result-data
  "The data type every value of type t is of: t names it, or names its
  constructors' states; nil otherwise."
  [t datas refs]
  (let [ds (distinct (for [m (members t)]
                       (cond (contains? datas m) m
                             (:ctor (get refs m)) (:base (get refs m))
                             :else nil)))]
    (when (and (= 1 (count ds)) (first ds)) (first ds))))

(defn- said
  "The constructors of fn f the spec names: a `fails` tag, a constructor
  state among the results of f's anns, or a constructor or its state named
  in a law that calls f."
  [e laws refs f]
  (let [calls-f? (fn [p] (some #(and (symbol? %) (= (name f) (name %))) (tree-seq coll? seq p)))
        ctor-kw (fn [s] (when (and (symbol? s) (:ctor (get refs (symbol (name s))))) (keyword (name s))))]
    (set (concat
           (keep #(when (= f (:fn (:fails %))) (:tag (:fails %))) laws)
           (for [{:keys [sig]} (get-in e [:clauses f]), m (members (:ret sig)) :let [k (ctor-kw m)] :when k] k)
           (for [{:keys [prop fails]} laws
                 :when (and (not fails) prop (calls-f? prop))
                 x (tree-seq coll? seq prop)
                 :let [k (cond (keyword? x) x
                               (and (symbol? x) (.endsWith (name x) "?"))
                               (ctor-kw (symbol (subs (name x) 0 (dec (count (name x))))))
                               :else (ctor-kw x))]
                 :when k]
             k)))))

(defn- returned
  "constructor keyword -> the first arguments of n draws that made fn f
  return it; a draw its :requires or signature refuses is skipped."
  [ctx target f sig seed n]
  (let [v (ns-resolve (the-ns target) f)]
    (reduce (fn [acc i]
              (let [args (vec (map-indexed (fn [j t] (draw ctx t (mod i 30) (+ seed i (* 7919 j))))
                                           (:params sig)))
                    r (try (apply @v args) (catch Throwable _ ::refused))]
                (if (and (vector? r) (keyword? (first r)) (not (contains? acc (first r))))
                  (assoc acc (first r) args)
                  acc)))
            {} (range n))))

(defn unsaid
  "[{:fn f :ctor :Tag :args [...]}]: each constructor a signed fn with a
  declared failure, and a data type for its result, returned on drawn
  arguments that the spec never names for it."
  [{:keys [e ctx target laws refs seed]}]
  (let [datas (data-ctors e)
        failing (set (keep #(:fn (:fails %)) laws))
        fns (for [[f sig] (sort-by key (:anns e))
                  :let [d (result-data (:ret sig) datas refs)]
                  :when (and d (contains? failing f) (seq (:params sig)) (ns-resolve (the-ns target) f))]
              [f sig d])]
    (when (seq fns)
      (let [wrapped (wrap! e)]
        (try
          (vec (for [[f sig d] fns
                     :let [said-f (said e laws refs f)]
                     [k args] (sort-by key (returned ctx target f sig (or seed 42) 100))
                     :when (and (contains? (get datas d) k) (not (contains? said-f k)))]
                 {:fn f :ctor k :args args}))
          (finally (unwrap! wrapped)))))))
