(ns writ.pattern
  "One-way matching of a pattern against a term.

  A pattern is a term some of whose leaves are variables.  Matching it
  against a term binds each variable to the part of the term where it
  stands, the same part wherever the variable recurs, and gives the
  bindings, or nil when no binding makes the pattern the term.  Only the
  pattern has variables: the term is taken as it is.

  The rewriter's rules, the hypotheses and lemmas it rewrites by, the
  law arguments a call pins, and a generic fn's type parameters at a
  call all match this way; each says what its variables are and which
  of its terms have parts, and adds its own cases around `bind` and
  `match-parts`."
  (:refer-clojure :exclude [bind]))

(defn bind
  "Bindings m with variable v bound to x: when v is bound already, m if
  it is bound to x and nil if not."
  [m v x]
  (cond (nil? m) nil
        (contains? m v) (when (= (get m v) x) m)
        :else (assoc m v x)))

(defn match-parts
  "Bindings m extended by (step p x m) for each pattern part p and the
  term's part x at its place, or nil when the two have different numbers
  of parts or a part does not match."
  [step ps xs m]
  (when (and (some? m) (= (count ps) (count xs)))
    (loop [ps (seq ps), xs (seq xs), m m]
      (if ps
        (when-let [m (step (first ps) (first xs) m)]
          (recur (next ps) (next xs) m))
        m))))

(defn match
  "Bindings m extended so that pattern pat is term x, or nil.  (var? p)
  says whether p is a variable; (parts? p x) whether p and x are
  composites to match part by part.  Anything else matches only an equal
  term."
  [var? parts? pat x m]
  (cond
    (nil? m) nil
    (var? pat) (bind m pat x)
    (parts? pat x) (match-parts #(match var? parts? %1 %2 %3) pat x m)
    :else (when (= pat x) m)))
