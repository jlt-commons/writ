(ns writ.lean.clj-model.truthy
  "Tests the model answers by truthiness (writ.lean.clj-model.translate). Whether `(seq x)` is
   nil is whether x is empty, and both throw on a scalar; the model answers empty? for every
   string, seq only for one in the Basic Multilingual Plane. So where a seq's value is only
   tested, it is `empty?` that is asked.

   The rewrites are source to source and take `r`, the translator's view of a form:
   `(:head r) locals f` names f's head (a special form, an intercepted let, a clojure.core
   var's name; nil for a local or no call), and `(:expand r) f` is f macroexpanded once in the
   source namespace (nil when it does not expand).")

(def ^:private truthy-macros
  "clojure.core macros a truthiness position is expanded through: their expansions are ifs and
   lets whose values are their tests' or branches'."
  '#{and or when when-not if-not cond})

(defn- call-of? [r locals nm f] (and (= nm ((:head r) locals f)) (= 2 (count f))))

(defn seq-test
  "`(if (seq x) t e)` is `(if (empty? x) e t)`, and `(if (not (seq x)) t e)` is
   `(if (empty? x) t e)`. nil when `c` is neither."
  [r locals c t e]
  (let [neg (call-of? r locals 'not c)
        s (if neg (second c) c)]
    (when (call-of? r locals 'seq s)
      (list 'if (list 'clojure.core/empty? (second s)) (if neg t e) (if neg e t)))))

(defn- expand [r locals f]
  (when (truthy-macros ((:head r) locals f)) ((:expand r) f)))

(defn- binders-of [bv] (set (filter symbol? (tree-seq coll? seq (take-nth 2 bv)))))

(defn- shadow [locals syms] (into locals (map (fn [s] [s ::shadowed])) syms))

(defn- truthy-only?
  "Is every occurrence of `g` in `f` in a truthiness position (`f` in one when `truthy?`)?
   An occurrence anywhere this does not follow (a call's argument, a fn, a quote, a let that
   rebinds g) counts as a value."
  [r locals g f truthy?]
  (let [free? #(not-any? #{g} (tree-seq coll? seq %))
        ok? #(truthy-only? r %1 g %2 %3)]
    (cond
      (= g f) truthy?
      (not (seq? f)) (free? f)
      :else
      (let [h ((:head r) locals f)]
        (cond
          (= 'if h) (let [[_ p a b] f]
                      (and (<= 3 (count f) 4) (ok? locals p true) (ok? locals a truthy?) (ok? locals b truthy?)))
          (= 'do h) (if (= 2 (count f)) (ok? locals (second f) truthy?) (free? f))
          ('#{not boolean} h) (if (= 2 (count f)) (ok? locals (second f) true) (free? f))
          ('#{let let*} h) (let [[_ bv & body] f]
                             (if (and (vector? bv) (= 1 (count body)) (not ((binders-of bv) g)))
                               (and (free? bv) (ok? (shadow locals (binders-of bv)) (first body) truthy?))
                               (free? f)))
          :else (if-let [m (expand r locals f)] (ok? locals m truthy?) (free? f)))))))

(defn- truthy-form
  "A form whose truthiness is `f`'s, wherever `f`'s value is only tested: `(seq x)` is
   `(not (empty? x))`, and the rewrite goes into the test and branches of an if, the body of a
   let, the argument of not and boolean, and through and, or, when, when-not, if-not and cond.
   A let's binding whose name the body only tests (`and`'s and `or`'s own) is a truthiness
   position too. Nothing is copied: the form keeps its shape, each test now a value the model
   computes. `(not (seq x))` and `(boolean (seq x))` are exactly `(empty? x)` and `(boolean
   (not (empty? x)))`, not only as truthy."
  [r locals f]
  (let [h ((:head r) locals f)
        go #(truthy-form r %1 %2)]
    (cond
      (call-of? r locals 'seq f) (list 'clojure.core/not (list 'clojure.core/empty? (second f)))
      (call-of? r locals 'not f)
      (let [x (second f)]
        (if (call-of? r locals 'seq x)
          (list 'clojure.core/empty? (second x))
          (list (first f) (go locals x))))
      (call-of? r locals 'boolean f) (list (first f) (go locals (second f)))
      (and (= 'if h) (<= 3 (count f) 4)) (apply list 'if (map #(go locals %) (rest f)))
      (and (= 'do h) (= 2 (count f))) (list 'do (go locals (second f)))
      (and ('#{let let*} h) (vector? (second f)) (= 3 (count f)))
      (let [[hd bv body] f
            inner (shadow locals (binders-of bv))
            [g init] bv
            bv' (if (and (= 2 (count bv)) (symbol? g) (truthy-only? r inner g body true))
                  [g (go locals init)]
                  bv)]
        (list hd bv' (go inner body)))
      :else (if-let [m (expand r locals f)] (go locals m) f))))

(defn truthy-test
  "`f`, whose value is only tested, rewritten by `truthy-form` when it calls seq and the
   rewrite changes it; nil otherwise."
  [r locals f]
  (when (some #(and (seq? %) (= 'seq ((:head r) locals %))) (tree-seq coll? seq f))
    (let [f' (truthy-form r locals f)]
      (when (not= f' f) f'))))
