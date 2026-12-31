(ns writ.prove.rewrite.rules
  "The structural rewrite rules, pattern -> template pairs over terms, and
  matching them.

  A rule is applied only once it is known to hold. It is sampled against
  the runtime with test.check the first time it matches in a session: one a
  sample refutes is never applied; one the samples bear out is applied as
  tested, and every proof that rewrote by it names it (`*used*`, a proof's
  :tested-rules). A rule is proved once the kernel has checked it a theorem
  about the Clojure model (writ.lean.clj-model.rules): `kernel-check!` does
  that, off the clock, for writ's rules, and is not on the prove path (it
  takes minutes), so a session that has not run it names every rule it
  rewrote by."
  (:require [clojure.string :as str]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [writ.pattern :as p]
            [writ.prove.term :as t :refer [head]]))

;; --- structural rules --------------------------------------------------------
;; ?E ?A ?B ?C are element lists, ?f a fn value, any other ?x a value.
;; A lazy seq tests an element only once it is read: what such a test
;; chooses is [:sq [:elems [:if c a b]]], the elements of an if, and never
;; the if itself, whose test runs wherever the seq stands.

(def pattern-rules
  '[;; seq: the bridge between nil and a collection
    [seq-nil       [:call seq [:nil]]                   [:nil]]
    [seq-empty     [:call seq [:sq [:enil]]]            [:nil]]
    [seq-cons      [:call seq [:sq [:econs ?h ?E]]]     [:sq [:econs ?h ?E]]]
    [seq-elems     [:call seq [:sq [:elems ?v]]]        [:call seq ?v]]
    ;; first is nil on an empty seqable, the head otherwise
    [first-nil     [:call first [:nil]]                 [:nil]]
    [first-empty   [:call first [:sq [:enil]]]          [:nil]]
    [first-cons    [:call first [:sq [:econs ?h ?E]]]   ?h]
    [first-elems   [:call first [:sq [:elems ?v]]]      [:call first ?v]]
    ;; rest is never nil
    [rest-nil      [:call rest [:nil]]                  [:sq [:enil]]]
    [rest-empty    [:call rest [:sq [:enil]]]           [:sq [:enil]]]
    [rest-cons     [:call rest [:sq [:econs ?h ?E]]]    [:sq ?E]]
    [rest-elems    [:call rest [:sq [:elems ?v]]]       [:call rest ?v]]
    ;; every sequential value is a seq term, and nothing else is one
    [sequential-sq  [:call sequential? [:sq ?E]]        [:lit true]]
    [sequential-nil [:call sequential? [:nil]]          [:lit false]]
    [sequential-fn  [:call sequential? [:fn ?p ?b]]     [:lit false]]
        ;; next is seq of rest; empty? is not seq; second is first of rest
    [next-def      [:call next ?x]                      [:call seq [:call rest ?x]]]
    [empty-def     [:call empty? ?x]                    [:call not [:call seq ?x]]]
    [second-def    [:call second ?x]                    [:call first [:call rest ?x]]]
    ;; count
    [count-nil     [:call count [:nil]]                 [:lit 0]]
    [count-empty   [:call count [:sq [:enil]]]          [:lit 0]]
    [count-cons    [:call count [:sq [:econs ?h ?E]]]   [:call + [:lit 1] [:call count [:sq ?E]]]]
    [count-app     [:call count [:sq [:eapp ?A ?B]]]    [:call + [:call count [:sq ?A]] [:call count [:sq ?B]]]]
    [count-elems   [:call count [:sq [:elems ?v]]]      [:call count ?v]]
    ;; cons onto a seqable
    [cons-def      [:call cons ?x ?v]                   [:sq [:econs ?x [:elems ?v]]]]
    ;; element lists
    [elems-nil     [:elems [:nil]]                      [:enil]]
    [elems-sq      [:elems [:sq ?E]]                    ?E]
    [app-nil       [:eapp [:enil] ?B]                   ?B]
    [app-cons      [:eapp [:econs ?h ?A] ?B]            [:econs ?h [:eapp ?A ?B]]]
    [app-nil-r     [:eapp ?A [:enil]]                   ?A]
    [app-assoc     [:eapp [:eapp ?A ?B] ?C]             [:eapp ?A [:eapp ?B ?C]]]
    ;; not
    [not-nil       [:call not [:nil]]                   [:lit true]]
    [not-sq        [:call not [:sq ?E]]                 [:lit false]]
    [not-fn        [:call not [:fn ?p ?b]]              [:lit false]]
    ;; filter and map
    [filter-nil    [:call filter ?f [:nil]]             [:sq [:enil]]]
    [filter-empty  [:call filter ?f [:sq [:enil]]]      [:sq [:enil]]]
    [filter-cons   [:call filter ?f [:sq [:econs ?h ?E]]]
                   [:sq [:elems [:if [:ap ?f ?h]
                                     [:sq [:econs ?h [:elems [:call filter ?f [:sq ?E]]]]]
                                     [:call filter ?f [:sq ?E]]]]]]
    [filter-elems  [:call filter ?f [:sq [:elems ?v]]]  [:call filter ?f ?v]]
    [filter-app    [:call filter ?f [:sq [:eapp ?A ?B]]]
                   [:sq [:eapp [:elems [:call filter ?f [:sq ?A]]] [:elems [:call filter ?f [:sq ?B]]]]]]
    [map-nil       [:call map ?f [:nil]]                [:sq [:enil]]]
    [map-empty     [:call map ?f [:sq [:enil]]]         [:sq [:enil]]]
    [map-cons      [:call map ?f [:sq [:econs ?h ?E]]]
                   [:sq [:econs [:ap ?f ?h] [:elems [:call map ?f [:sq ?E]]]]]]
    [map-elems     [:call map ?f [:sq [:elems ?v]]]     [:call map ?f ?v]]
    ;; apply of a comparison walks the list pairwise; it needs one argument
    [apply-le-nil     [:call apply [:cfn <=] [:nil]]              [:bottom]]
    [apply-le-empty   [:call apply [:cfn <=] [:sq [:enil]]]       [:bottom]]
    [apply-le-one     [:call apply [:cfn <=] [:sq [:econs ?a [:enil]]]] [:lit true]]
    [apply-le-more    [:call apply [:cfn <=] [:sq [:econs ?a [:econs ?b ?E]]]]
                       [:if [:call <= ?a ?b] [:call apply [:cfn <=] [:sq [:econs ?b ?E]]] [:lit false]]]
    [apply-le-elems   [:call apply [:cfn <=] [:sq [:elems ?v]]]   [:call apply [:cfn <=] ?v]]
    [apply-lt-nil     [:call apply [:cfn <] [:nil]]              [:bottom]]
    [apply-lt-empty   [:call apply [:cfn <] [:sq [:enil]]]       [:bottom]]
    [apply-lt-one     [:call apply [:cfn <] [:sq [:econs ?a [:enil]]]] [:lit true]]
    [apply-lt-more    [:call apply [:cfn <] [:sq [:econs ?a [:econs ?b ?E]]]]
                       [:if [:call < ?a ?b] [:call apply [:cfn <] [:sq [:econs ?b ?E]]] [:lit false]]]
    [apply-lt-elems   [:call apply [:cfn <] [:sq [:elems ?v]]]   [:call apply [:cfn <] ?v]]
    [apply-ge-nil     [:call apply [:cfn >=] [:nil]]              [:bottom]]
    [apply-ge-empty   [:call apply [:cfn >=] [:sq [:enil]]]       [:bottom]]
    [apply-ge-one     [:call apply [:cfn >=] [:sq [:econs ?a [:enil]]]] [:lit true]]
    [apply-ge-more    [:call apply [:cfn >=] [:sq [:econs ?a [:econs ?b ?E]]]]
                       [:if [:call >= ?a ?b] [:call apply [:cfn >=] [:sq [:econs ?b ?E]]] [:lit false]]]
    [apply-ge-elems   [:call apply [:cfn >=] [:sq [:elems ?v]]]   [:call apply [:cfn >=] ?v]]
    [apply-gt-nil     [:call apply [:cfn >] [:nil]]              [:bottom]]
    [apply-gt-empty   [:call apply [:cfn >] [:sq [:enil]]]       [:bottom]]
    [apply-gt-one     [:call apply [:cfn >] [:sq [:econs ?a [:enil]]]] [:lit true]]
    [apply-gt-more    [:call apply [:cfn >] [:sq [:econs ?a [:econs ?b ?E]]]]
                       [:if [:call > ?a ?b] [:call apply [:cfn >] [:sq [:econs ?b ?E]]] [:lit false]]]
    [apply-gt-elems   [:call apply [:cfn >] [:sq [:elems ?v]]]   [:call apply [:cfn >] ?v]]
    ;; not=, max, min and abs, as the comparisons clojure.core makes
    [not=-def      [:call not= ?x ?y]                   [:call not [:call = ?x ?y]]]
    ;; even? and odd? are a remainder by 2, which integer arithmetic reads
    [even-def      [:call even? ?x]                     [:call = [:call mod ?x [:lit 2]] [:lit 0]]]
    [odd-def       [:call odd? ?x]                      [:call = [:call mod ?x [:lit 2]] [:lit 1]]]
    ;; true? and false? are equality with the one boolean
    [true?-def     [:call true? ?x]                     [:call = ?x [:lit true]]]
    [false?-def    [:call false? ?x]                    [:call = ?x [:lit false]]]
    [boolean-def   [:call boolean ?x]                   [:if ?x [:lit true] [:lit false]]]
    [abs-def       [:call abs ?a]                       [:if [:call neg? ?a] [:call - ?a] ?a]]
    ;; a comparison of three is two, the second only if the first holds
    [le3           [:call <= ?a ?b ?c]                  [:if [:call <= ?a ?b] [:call <= ?b ?c] [:lit false]]]
    [lt3           [:call < ?a ?b ?c]                   [:if [:call < ?a ?b] [:call < ?b ?c] [:lit false]]]
    [ge3           [:call >= ?a ?b ?c]                  [:if [:call >= ?a ?b] [:call >= ?b ?c] [:lit false]]]
    [gt3           [:call > ?a ?b ?c]                   [:if [:call > ?a ?b] [:call > ?b ?c] [:lit false]]]
    [eq3           [:call = ?a ?b ?c]                   [:if [:call = ?a ?b] [:call = ?b ?c] [:lit false]]]
    ;; every? and some walk the list
    [every-nil     [:call every? ?f [:nil]]             [:lit true]]
    [every-empty   [:call every? ?f [:sq [:enil]]]      [:lit true]]
    [every-cons    [:call every? ?f [:sq [:econs ?h ?E]]]
                   [:if [:ap ?f ?h] [:call every? ?f [:sq ?E]] [:lit false]]]
    [every-elems   [:call every? ?f [:sq [:elems ?v]]]  [:call every? ?f ?v]]
    [every-app     [:call every? ?f [:sq [:eapp ?A ?B]]]
                   [:if [:call every? ?f [:sq ?A]] [:call every? ?f [:sq ?B]] [:lit false]]]
    [some-nil      [:call some ?f [:nil]]               [:nil]]
    [some-empty    [:call some ?f [:sq [:enil]]]        [:nil]]
    [some-cons     [:call some ?f [:sq [:econs ?h ?E]]]
                   [:if [:ap ?f ?h] [:ap ?f ?h] [:call some ?f [:sq ?E]]]]
    [some-elems    [:call some ?f [:sq [:elems ?v]]]    [:call some ?f ?v]]
    ;; take and drop count down with pos? and dec, as clojure.core's do,
    ;; so these hold for any count
    [take-nil      [:call take ?n [:nil]]               [:sq [:enil]]]
    [take-empty    [:call take ?n [:sq [:enil]]]        [:sq [:enil]]]
    [take-cons     [:call take ?n [:sq [:econs ?h ?E]]]
                   [:sq [:elems [:if [:call pos? ?n]
                                     [:sq [:econs ?h [:elems [:call take [:call dec ?n] [:sq ?E]]]]]
                                     [:sq [:enil]]]]]]
    [take-elems    [:call take ?n [:sq [:elems ?v]]]    [:call take ?n ?v]]
    [drop-nil      [:call drop ?n [:nil]]               [:sq [:enil]]]
    [drop-empty    [:call drop ?n [:sq [:enil]]]        [:sq [:enil]]]
    [drop-cons     [:call drop ?n [:sq [:econs ?h ?E]]]
                   [:sq [:elems [:if [:call pos? ?n]
                                     [:call drop [:call dec ?n] [:sq ?E]]
                                     [:sq [:econs ?h ?E]]]]]]
    ;; drop of a value's elements is drop of it only for an integer n: a
    ;; vector's drop tests n at once, a seq's not before it is walked,
    ;; so (drop nil []) throws and (drop nil (seq [])) is () -- the
    ;; rewriter's drop-rule
    ;; keep is map then filter some?, in one walk
    [keep-nil      [:call keep ?f [:nil]]               [:sq [:enil]]]
    [keep-empty    [:call keep ?f [:sq [:enil]]]        [:sq [:enil]]]
    [keep-cons     [:call keep ?f [:sq [:econs ?h ?E]]]
                   [:sq [:elems [:if [:call some? [:ap ?f ?h]]
                                     [:sq [:econs [:ap ?f ?h] [:elems [:call keep ?f [:sq ?E]]]]]
                                     [:call keep ?f [:sq ?E]]]]]]
    [keep-elems    [:call keep ?f [:sq [:elems ?v]]]    [:call keep ?f ?v]]
    ;; mapcat concatenates what f gives each element
    [mapcat-nil    [:call mapcat ?f [:nil]]             [:sq [:enil]]]
    [mapcat-empty  [:call mapcat ?f [:sq [:enil]]]      [:sq [:enil]]]
    [mapcat-cons   [:call mapcat ?f [:sq [:econs ?h ?E]]]
                   [:sq [:eapp [:elems [:ap ?f ?h]] [:elems [:call mapcat ?f [:sq ?E]]]]]]
    [mapcat-elems  [:call mapcat ?f [:sq [:elems ?v]]]  [:call mapcat ?f ?v]]
    ;; reverse puts the head last
    [reverse-nil   [:call reverse [:nil]]               [:sq [:enil]]]
    [reverse-empty [:call reverse [:sq [:enil]]]        [:sq [:enil]]]
    [reverse-cons  [:call reverse [:sq [:econs ?h ?E]]]
                   [:sq [:eapp [:elems [:call reverse [:sq ?E]]] [:econs ?h [:enil]]]]]
    [reverse-elems [:call reverse [:sq [:elems ?v]]]    [:call reverse ?v]]
    ;; vec, mapv and filterv are their seq's elements, as a vector: read as
    ;; map and filter alone, they were seqs, and (vector? (mapv f xs)) false
    ;; (writ-c7d.44); remove and not-any? are filter and some, negated
    [vec-def       [:call vec ?x]                       [:sq [:elems ?x] :vector]]
    [mapv-def      [:call mapv ?f ?x]                   [:sq [:elems [:call map ?f ?x]] :vector]]
    [filterv-def   [:call filterv ?f ?x]                [:sq [:elems [:call filter ?f ?x]] :vector]]
    [remove-def    [:call remove ?f ?x]                 [:call filter [:fn [%rm] [:call not [:ap ?f %rm]]] ?x]]
    [not-any-def   [:call not-any? ?f ?x]               [:call not [:call some ?f ?x]]]
    ;; apply + sums from the left, as + of more than two does: of nothing
    ;; it is 0, of one (+ a), which is a itself even when a is nil, and of
    ;; more the sum of the first two then the rest -- in that order, so a
    ;; sum of doubles rounds as Clojure's does
    [apply-sum-nil     [:call apply [:cfn +] [:nil]]                [:lit 0]]
    [apply-sum-empty   [:call apply [:cfn +] [:sq [:enil]]]         [:lit 0]]
    [apply-sum-one     [:call apply [:cfn +] [:sq [:econs ?a [:enil]]]]  [:call + ?a]]
    [apply-sum-more    [:call apply [:cfn +] [:sq [:econs ?a [:econs ?b ?E]]]]
                       [:call apply [:cfn +] [:sq [:econs [:call + ?a ?b] ?E]]]]
    [apply-sum-elems   [:call apply [:cfn +] [:sq [:elems ?v]]]     [:call apply [:cfn +] ?v]]])

(defn pvar? [x] (and (symbol? x) (str/starts-with? (name x) "?")))

(defn- pvars [pat] (distinct (filter pvar? (tree-seq vector? seq pat))))

(defn- ->logic
  "Pattern pat with its variables put in from bindings m."
  [pat m]
  (cond (pvar? pat) (get m pat)
        (vector? pat) (mapv #(->logic % m) pat)
        :else pat))

(defn rule-key [t]
  (when (vector? t)
    (if (= :call (head t)) [:call (second t)] [(head t)])))

(def indexed
  (delay (group-by (comp rule-key second) pattern-rules)))

(defn- rule-parts?
  "A rule pattern's vector is matched part by part against a sequential term."
  [pat t]
  (and (vector? pat) (sequential? t)))

(defn- match
  "The bindings m extended so that pattern pat is term t, or nil.  A
  pattern variable binds the subterm where it stands; every rule's left
  side names each of its variables once.  A rule reads a sequential's
  elements, never its kind, so its [:sq ?E] matches [:sq E k] too."
  [pat t m]
  (cond
    (nil? m) nil
    (pvar? pat) (p/bind m pat t)
    (rule-parts? pat t)
    (p/match-parts match pat
                   (if (and (= :sq (first pat)) (= 2 (count pat)) (= :sq (head t)) (= 3 (count t)))
                     (subvec (vec t) 0 2)
                     t)
                   m)
    :else (when (= pat t) m)))

(defn match-rule
  "Rewrite t by one pattern rule, or nil: the rule's left side matched
  against t, and its right side built from what that bound."
  [[_ lhs rhs] t]
  (when-let [m (match lhs t {})]
    (->logic rhs m)))

(declare rule-status)

(def ^:dynamic *used*
  "When bound to an atom, the names of the tested (not kernel-proved) rules
  a rewrite applied are conj'd onto it."
  nil)

(defn apply-patterns
  "Rewrite t by the first of rules that matches it and holds (`rule-status`
  not :refuted)."
  [rules t]
  (some (fn [r]
          (when-let [x (match-rule r t)]
            (let [st (:status (rule-status r))]
              (when-not (= :refuted st)
                (when (and *used* (= :tested st)) (swap! *used* conj (first r)))
                x))))
        rules))

;; --- checking the rules against the runtime ----------------------------------------

(def sample-fns
  [[:fn '[p] [:call 'inc 'p]]
   [:fn '[p] [:call 'odd? 'p]]
   [:fn '[p] [:call '< 'p [:lit 3]]]
   [:fn '[p] [:call 'list 'p 'p]]])

(def gen-int (gen/choose -5 5))

(def gen-value
  ;; a NaN now and then, alone and inside a seq: a rule must hold for them too
  (gen/frequency [[1 (gen/return nil)]
                  [3 gen-int]
                  [1 (gen/return ##NaN)]
                  [3 (gen/one-of [(gen/list gen-int) (gen/vector gen-int)])]
                  [1 (gen/list (gen/one-of [gen-int (gen/return ##NaN)]))]
                  [1 (gen/list (gen/list gen-int))]]))

(defn- gen-for [v]
  (let [n (name v)]
    (cond
      (contains? #{"?E" "?A" "?B" "?C"} n) (gen/fmap (fn [xs] [:term (t/elems-of (map t/value->term xs))])
                                                     (gen/list gen-int))
      (= "?f" n) (gen/fmap (fn [f] [:term f]) (gen/elements sample-fns))
      (= "?p" n) (gen/return [:term '[p]])
      (= "?b" n) (gen/return [:term [:lit 1]])
      :else (gen/fmap (fn [x] [:term (t/value->term x)]) gen-value))))

(defn realize
  "Force every lazy seq inside v, so a throw during realisation counts as
  the term not returning -- laws compare realised values."
  [v]
  (cond (seq? v) (doall (map realize v))
        (coll? v) (do (doseq [x v] (realize x)) v)
        :else v))

(defn returns [f]
  (try [:ok (realize (f))] (catch Throwable _ nil)))

(defn check-rule
  "Check one pattern rule against the runtime: whenever its left side
  returns a value, its right side returns an = value."
  [[nm lhs rhs] trials seed]
  (let [vs (vec (pvars lhs))
        p (prop/for-all* (mapv gen-for vs)
            (fn [& terms]
              (let [m (zipmap vs (map second terms))
                    fill (fn fill [x] (cond (pvar? x) (get m x)
                                            (vector? x) (mapv fill x)
                                            :else x))
                    l (returns #(t/evaluate (fill lhs)))]
                (or (nil? l)
                    ;; compared with same: a NaN on both sides is the same value
                    (let [r (returns #(t/evaluate (fill rhs)))]
                      (and r (t/same (second l) (second r))))))))
        res (tc/quick-check trials p :seed seed)]
    (if (:pass? res)
      {:rule nm :ok true}
      {:rule nm :ok false :counterexample (get-in res [:shrunk :smallest])})))

(defn self-test
  "Check every pattern rule (or `rules`) against the runtime."
  ([] (self-test pattern-rules 200 42))
  ([rules trials seed]
   (let [rs (mapv #(check-rule % trials seed) rules)]
     {:ok (every? :ok rs) :failures (vec (remove :ok rs)) :checked (count rs)})))

;; --- what a rule rests on -------------------------------------------------------------

(defonce ^:private sampled (atom {}))

(defn- kernel-verdict
  "The kernel's verdict on rule, when this session has made it; nil when not."
  [rule]
  ((requiring-resolve 'writ.lean.clj-model.rules/verdict) rule))

(defn rule-status
  "What rule `[nm lhs rhs]` rests on: {:status :proved :kernel ..} when the kernel has
  checked it in this session (`kernel-check!`); otherwise sampled against the runtime once
  per session, :tested when the samples bear it out and :refuted, never applied, when one
  does not."
  [rule]
  (let [k (kernel-verdict rule)]
    (if (= :proved (:status k))
      {:status :proved :kernel k}
      (or (get @sampled rule)
          (let [c (check-rule rule 200 42)
                v (if (:ok c)
                    {:status :tested}
                    {:status :refuted :counterexample (:counterexample c)})]
            (swap! sampled assoc rule v)
            v)))))

(defn kernel-check!
  "Have the kernel check `rules` (writ's own by default) as theorems about the Clojure model,
  off the clock, once per session; from then on a proof that rewrites by one it proved does
  not name it as tested. Takes minutes. Returns rule name → the kernel's verdict."
  ([] (kernel-check! pattern-rules))
  ([rules]
   (let [check (requiring-resolve 'writ.lean.clj-model.rules/check-rule!)]
     (into {} (map (fn [r] [(first r) (check r)])) rules))))
