(ns writ.lean.init-supplement
  "@[simp] lemmas of Lean's Init that writ's Init subset (resources/writ/kernel/init.ndjson.gz)
  leaves out, though the definitions they are about are in it.  Lean's simp closes
  `isSome (List.head? []) = true` with `List.head?_nil` and `Option.isSome_none`; without them
  writ's simp is stuck where Lean's is not.

  Each lemma is stated as Lean 4.36 states it (Init/Data/Option/Basic.lean,
  Init/Data/List/Basic.lean), is proved by `rfl` there and here, and is admitted by the kernel
  like any other declaration, so nothing here is trusted: a wrong statement would be refused
  (or, if it held, be a true theorem under Lean's name).  A lemma is added only when the
  environment lacks its name and has every constant its statement mentions."
  (:require [writ.kernel.env :as kenv]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]))

(def ^:private u (l/param (n/from-string "u_1")))
(def ^:private su (l/succ u))

(defn- c [s & lvls] (e/const (n/from-string s) (vec lvls)))
(defn- ap [f & xs] (e/mk-apps f xs))
(defn- b [i] (e/bvar i))

(defn- implicits
  "∀ {x : t} ..., body (or fun, kind e/lam); types and body in de Bruijn form."
  [kind binders body]
  (reduce (fn [acc [nm t]] (kind nm t acc :implicit)) body (rseq binders)))

(defn- lemma
  "Lean's `@[simp] theorem nm {binders} : @Eq.{v} ty lhs rhs := rfl`."
  [nm binders v ty lhs rhs]
  {:name nm
   :type (implicits e/pi binders (ap (c "Eq" v) ty lhs rhs))
   :value (implicits e/lam binders (ap (c "Eq.refl" v) ty rhs))})

(def ^:private alpha ["α" (e/sort su)])

(def lemmas
  "The supplement, in Lean's source order."
  [;; Init/Data/Option/Basic.lean
   (lemma "Option.getD_none" [alpha ["a" (b 0)]] su (b 1)
          (ap (c "Option.getD" u) (b 1) (ap (c "Option.none" u) (b 1)) (b 0)) (b 0))
   (lemma "Option.getD_some" [alpha ["a" (b 0)] ["b" (b 1)]] su (b 2)
          (ap (c "Option.getD" u) (b 2) (ap (c "Option.some" u) (b 2) (b 1)) (b 0)) (b 1))
   (lemma "Option.isSome_none" [alpha] (l/succ l/zero) (c "Bool")
          (ap (c "Option.isSome" u) (b 0) (ap (c "Option.none" u) (b 0))) (c "Bool.false"))
   ;; Init/Data/List/Basic.lean
   (lemma "List.head?_nil" [alpha] su (ap (c "Option" u) (b 0))
          (ap (c "List.head?" u) (b 0) (ap (c "List.nil" u) (b 0))) (ap (c "Option.none" u) (b 0)))
   (lemma "List.head?_cons" [alpha ["a" (b 0)] ["l" (ap (c "List" u) (b 1))]] su (ap (c "Option" u) (b 2))
          (ap (c "List.head?" u) (b 2) (ap (c "List.cons" u) (b 2) (b 1) (b 0))) (ap (c "Option.some" u) (b 2) (b 1)))
   (lemma "List.tail_nil" [alpha] su (ap (c "List" u) (b 0))
          (ap (c "List.tail" u) (b 0) (ap (c "List.nil" u) (b 0))) (ap (c "List.nil" u) (b 0)))
   (lemma "List.tail_cons" [alpha ["a" (b 0)] ["as" (ap (c "List" u) (b 1))]] su (ap (c "List" u) (b 2))
          (ap (c "List.tail" u) (b 2) (ap (c "List.cons" u) (b 2) (b 1) (b 0))) (b 0))])

(defn- constants-of [x]
  (let [out (volatile! #{})]
    (e/replace x (fn [_ _] false) (fn [y _] (when (e/const? y) (vswap! out conj (e/const-name y)) y)))
    @out))

(defn add-lemmas
  "[env' names]: env with each supplement lemma it can state and lacks, admitted by the kernel;
  names are the ones added, in order."
  [env]
  (reduce (fn [[env added] {:keys [name type value]}]
            (let [nm (n/from-string name)]
              (if (or (kenv/lookup env nm)
                      (not-every? #(kenv/lookup env %) (constants-of type)))
                [env added]
                [(tc/add-decl env {:kind :thm :name nm :level-params [(n/from-string "u_1")]
                                   :type type :value value :all [nm]})
                 (conj added name)])))
          [env []]
          lemmas))
