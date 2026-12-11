(ns writ.arity
  "Fns of more than one arity, read as one fn per arity.

    (defn clamp ([x] (clamp x 0 10)) ([x lo hi] (max lo (min hi x))))

  is read as two defns, `clamp%1` and `clamp%3`, and every call of
  `clamp` in the namespace as a call of the arity its argument count
  names: (clamp x) is (clamp%1 x).  Everything past the reading -- the
  static rules, termination, types, the prover -- then sees fns of one
  arity each.  The code itself is not changed: it runs as written.

  A multi-arity fn is read only where it is called; used as a value, or
  shadowed by a local of its name, it is refused, since no one arity
  stands for it.  A variadic arity is refused too.  The arities of one fn
  may call each other one way -- a short arity filling in defaults for a
  long one -- and are ordered callee first; arities that call each other
  both ways are mutually recursive."
  (:require [clojure.string :as str]))

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn arity-name
  "The name arity n of fn f is read under: f%n."
  [f n]
  (symbol (namespace f) (str (name f) "%" n)))

(defn split-name
  "[f n] of a name arity-name gives, or nil."
  [s]
  (when (symbol? s)
    (when-let [[_ base n] (re-matches #"(.+)%(\d+)" (name s))]
      [(symbol (namespace s) base) (parse-long n)])))

(defn display
  "Text with each `f%n` written as `f` (arity n), for a reader who wrote
  one multi-arity f."
  [s]
  (when s
    (str/replace s #"`([^`\s]+)%(\d+)`" "`$1` (arity $2)")))

(defn- defn-head? [f]
  (and (seq? f) (contains? '#{defn defn-} (first f)) (symbol? (second f))))

(defn- check-arities!
  "Refuse a multi-arity defn writ cannot read: a form after its arities
  that is not an attribute map, an arity with no parameter vector, a
  variadic arity, or two arities of one count."
  [nm arities trail]
  (when (or (next trail) (and (seq trail) (not (map? (first trail)))))
    (fail! "`" nm "` has a form after its arities that is not an attribute map"))
  (doseq [a arities]
    (when-not (vector? (first a))
      (fail! "`" nm "` has an arity that does not start with a parameter vector: " (pr-str a)))
    (when (some #{'&} (first a))
      (fail! "`" nm "` has a variadic arity " (pr-str (first a))
             "; writ reads fns of fixed arities only")))
  (when-let [d (first (for [[n c] (frequencies (map (comp count first) arities)) :when (> c 1)] n))]
    (fail! "`" nm "` has two arities of " d " parameter(s)")))

(defn- parts
  "{:head :name :doc :attrs :arities [[params body] ...]} of a multi-arity
  defn, or nil for a defn of one arity."
  [f]
  (when (defn-head? f)
    (let [[head nm & tail] f
          [doc tail] (if (string? (first tail)) [(first tail) (rest tail)] [nil tail])
          [attrs tail] (if (map? (first tail)) [(first tail) (rest tail)] [nil tail])]
      (when (and (seq tail) (seq? (first tail)))
        (let [[arities trail] (split-with seq? tail)]
          (check-arities! nm arities trail)
          {:head head :name nm :doc doc
           :attrs (merge attrs (first trail))
           :arities (mapv (fn [a] [(first a) (rest a)]) arities)})))))

(defn arities-of
  "[[params body] ...] of a multi-arity defn, or nil."
  [f]
  (:arities (parts f)))

(defn multi
  "{f #{n ...}} for each multi-arity defn among forms."
  [forms]
  (into {} (keep (fn [f] (when-let [p (parts f)]
                           [(:name p) (set (map (comp count first) (:arities p)))])))
        forms))

(defn- base-of
  "The multi-arity fn symbol s names, plainly or qualified by ns, or nil."
  [arities ns s]
  (when (symbol? s)
    (cond
      (nil? (namespace s)) (when (contains? arities s) s)
      (and ns (= (namespace s) (str ns))) (let [b (symbol (name s))]
                                            (when (contains? arities b) b)))))

(defn call-arities
  "{f #{n}}: the arities of each multi-arity fn of target among the
  qualified names of defs (a defn per arity, f%n), which a law's call of
  f is sent to by rewrite-calls."
  [target defs]
  (reduce (fn [m q] (let [[b n] (split-name q)]
                      (if (and b (= (namespace q) (str target)))
                        (update m (symbol (name b)) (fnil conj #{}) n)
                        m)))
          {} defs))

(defn rewrite-calls
  "form with each call of a fn of arities ({f #{n}}) made a call of the
  arity its argument count names, under the name s it was called by.  The
  fns may be named plainly or qualified by ns.  strict? refuses any other
  use of such a fn; otherwise it is left as it is."
  ([arities ns form] (rewrite-calls arities ns form true))
  ([arities ns form strict?]
   (if (empty? arities)
     form
     (letfn [(walk [x]
               (cond
                 (and (seq? x) (= 'quote (first x))) x

                 (and (seq? x) (base-of arities ns (first x)))
                 (let [s (first x), b (base-of arities ns s), n (count (rest x))]
                   (if (contains? (get arities b) n)
                     (with-meta (apply list (arity-name s n) (map walk (rest x))) (meta x))
                     (if strict?
                       (fail! "`" b "` is called with " n " argument(s), but its arities take "
                              (str/join ", " (sort (get arities b))))
                       (with-meta (apply list (map walk x)) (meta x)))))

                 (and strict? (base-of arities ns x))
                 (fail! "`" (base-of arities ns x) "` has more than one arity, and writ reads it "
                        "only where it is called: it is used here as a value, or a local "
                        "takes its name")

                 (seq? x) (with-meta (apply list (map walk x)) (meta x))
                 (vector? x) (with-meta (mapv walk x) (meta x))
                 (map-entry? x) (mapv walk x)
                 (map? x) (with-meta (into (empty x) (map (fn [[k v]] [(walk k) (walk v)])) x) (meta x))
                 (set? x) (with-meta (into (empty x) (map walk) x) (meta x))
                 :else x))]
       (walk form)))))

(defn- callee-arities
  "The arities of f that form calls, f's calls read already."
  [f form]
  (set (keep (fn [x] (when (seq? x)
                       (let [[b n] (split-name (first x))]
                         (when (= b f) n))))
             (tree-seq coll? seq form))))

(defn- ordered
  "The arity defns of one fn, each after the arities it calls.  Arities
  that call each other are mutually recursive, and refused."
  [f defns]
  (let [calls (into {} (for [[n d] defns] [n (disj (callee-arities f (drop 3 d)) n)]))]
    (loop [done [], left (set (keys defns))]
      (if (empty? left)
        (mapv defns done)
        (let [ready (sort (filter #(every? (set done) (get calls %)) left))]
          (when (empty? ready)
            (let [n (first (sort left)), m (first (filter left (get calls n)))]
              (fail! "`" f "` arities " n " and " m " call each other: `" (arity-name f n)
                     "` and `" (arity-name f m) "` are mutually recursive, which writ does not "
                     "read")))
          (recur (into done ready) (reduce disj left ready)))))))

(defn ns-of
  "The namespace named by the ns form among forms, or nil."
  [forms]
  (some #(when (and (seq? %) (= 'ns (first %)) (symbol? (second %))) (second %)) forms))

(defn split-forms
  "forms with each multi-arity defn read as a defn per arity, in its
  place, and every call of one, in every form, of the arity it names.
  ns is the namespace the forms are of, for calls qualified by it."
  ([forms] (split-forms forms (ns-of forms)))
  ([forms ns]
   (let [arities (multi forms)]
     (if (empty? arities)
       forms
       (vec (mapcat
              (fn [f]
                (if-let [{:keys [head name doc attrs] :as p} (parts f)]
                  (ordered name
                           (into {} (for [[params body] (:arities p)
                                          :let [n (count params)]]
                                      [n (apply list head
                                                (with-meta (arity-name name n) (meta name))
                                                (concat (when doc [doc]) (when (seq attrs) [attrs])
                                                        [params]
                                                        (rewrite-calls arities ns body)))])))
                  [(if (and (seq? f) (= 'ns (first f))) f (rewrite-calls arities ns f))]))
              forms))))))

(defn signed-arities
  "[anns contracts] with each key that signs an arity of a multi-arity fn
  ({f #{n}}, as `multi` gives) made that arity's name: an ann of f with n
  params signs f%n.  An ann of n params of a fn with no such arity, or
  anns of several arities of a fn of one, are refused."
  [anns contracts multi]
  (let [key-of (fn [f]
                 (if-let [as (get multi f)]
                   (let [n (count (:params (get anns f)))]
                     (when-not (contains? as n)
                       (fail! "`ann " f "` gives " n " parameter type(s), but the arities of `" f
                              "` take " (str/join ", " (sort as))))
                     (arity-name f n))
                   (if-let [[b n] (split-name f)]
                     (do (when-not (contains? multi b)
                           (fail! "the spec signs more than one arity of `" b "`, but `" b
                                  "` has one arity, or is not a defn of the target"))
                         (when-not (contains? (get multi b) n)
                           (fail! "`ann " b "` gives " n " parameter type(s), but the arities of `" b
                                  "` take " (str/join ", " (sort (get multi b)))))
                         f)
                     f)))]
    [(into {} (for [[f s] anns] [(key-of f) s]))
     (into {} (for [[f c] contracts] [(if (contains? anns f) (key-of f) f) c]))]))
