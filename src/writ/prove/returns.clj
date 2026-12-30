(ns writ.prove.returns
  "Whether a term returns wherever a goal does.

  A proof says its law holds or throws, so an induction hypothesis says
  the same of the smaller value, and is a fact only where it returns.  A
  case of an induction is about the inputs at which its goal returns, and
  a goal that returned ran every call it does not choose between: (if c a
  b) ran c.  So a hypothesis made of those calls, and of fns that never
  throw, returned too."
  (:require [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.known :as k]
            [writ.prove.term :as t :refer [head]]))

(defn ran
  "The calls that ran if n, a normal form, returned: not one in a branch
  of an if, nor an element of a sequence, which may be lazy and unread."
  [n]
  (case (head n)
    :if (recur (second n))
    (:call :app) (into #{n} (mapcat ran) (drop 2 n))
    :ap (into #{n} (mapcat ran) (rest n))
    :lin (into #{} (mapcat (comp ran first)) (nth n 2))
    (:le :ieq) (recur (second n))
    #{}))

(def ^:private never-throws
  "The clojure.core fns that return whatever they are given."
  '#{not nil? some? true? false? boolean boolean? keyword? symbol? string? char? number?
     integer? int? map? vector? sequential? set? coll? fn? vector list})

(def ^:private reads-a-list
  "Those that return when given a list, a vector or nil."
  '#{seq first second rest next empty? count})

(def ^:private of-integers '#{+ - * inc dec < <= > >= min max})

(defn- list-value?
  "Is x a sequence by its form, or a variable of a type of them?"
  [ctx x]
  (or (contains? #{:sq :nil} (head x))
      (and (symbol? x)
           (let [ty (get-in ctx [:types x])]
             (and (seq? ty) (contains? '#{List Vec} (first ty)))))))

(defn- returns-given?
  "Does clojure.core's f return, given args, each of which did?  = reads
  its arguments to the end, and one may be a lazy sequence that throws
  there, so only against a scalar does it."
  [ctx f args]
  (or (contains? never-throws f)
      (and (= '= f) (= 2 (count args)) (some #(contains? #{:lit :nil} (head %)) args))
      (and (contains? reads-a-list f) (= 1 (count args)) (list-value? ctx (first args)))
      (and (contains? of-integers f) (seq args) (every? #(k/int-term? ctx %) args))))

(def ^:private open-limit
  "How many definitions deep a call is opened."
  4)

(defn- ran?
  "Is call t, whose first k parts are its head and name, one of calls?
  Its arguments are normalised and the call is not: unfolded, it may come
  to one of calls and have dropped another that throws on the way."
  [ctx calls k t]
  (contains? calls (into (subvec t 0 k) (map #(rw/normalize ctx %)) (subvec t k))))

(declare returns?)

(defn- app-returns?
  "Does a call of the target's or the spec's f return?  Where its body
  does, unless it is recursive, when nothing here says it ends."
  [ctx calls [_ f & args] depth]
  (let [{:keys [params body recursive?]} (get-in ctx [:defs f])]
    (and body (not recursive?) (pos? depth) (= (count params) (count args))
         (returns? ctx calls (t/subst body (zipmap params args)) (dec depth)))))

(defn returns?
  "Does t return, under ctx, wherever each of calls does?"
  ([ctx calls t] (returns? ctx calls t open-limit))
  ([ctx calls t depth]
   (let [ok? #(returns? ctx calls % depth)]
     (case (head t)
       (nil :lit :nil :enil :fn :cfn :dfn) true
       (:sq :le :ieq) (ok? (second t))
       (:econs :eapp) (every? ok? (rest t))
       :lin (every? (comp ok? first) (nth t 2))
       :if (let [[_ c a b] t]
             (and (ok? c)
                  (case (rw/truthiness ctx (rw/normalize ctx c))
                    true (ok? a)
                    false (ok? b)
                    (and (ok? a) (ok? b)))))
       :ap (and (every? ok? (rest t)) (ran? ctx calls 1 t))
       (:call :app)
       (let [[kind f & args] t]
         (and (every? ok? args)
              (or (= 'writ.prove.term/strict f)
                  (ran? ctx calls 2 t)
                  (if (= :call kind)
                    (returns-given? ctx f args)
                    (app-returns? ctx calls t depth)))))
       false))))
