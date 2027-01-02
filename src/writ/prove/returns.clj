(ns writ.prove.returns
  "Whether a term returns wherever a goal does.

  A proof says its law holds or throws, so an induction hypothesis says
  the same of the smaller value, and is a fact only where it returns.  A
  case of an induction is about the inputs at which its goal returns, and
  a goal that returned ran every call it does not choose between: (if c a
  b) ran c.  So a hypothesis made of those calls, and of fns that never
  throw, returned too."
  (:require [clojure.set :as set]
            [writ.prove.rewrite :as rw]
            [writ.prove.rewrite.known :as k]
            [writ.prove.term :as t :refer [head]]))

(defn ran
  "The calls that ran if n, a normal form, returned: a branch of an if
  only when it ran in both branches, and never an element of a sequence,
  which may be lazy and unread."
  [n]
  (case (head n)
    :if (into (ran (second n)) (set/intersection (ran (nth n 2)) (ran (nth n 3))))
    (:call :app) (into #{n} (mapcat ran) (drop 2 n))
    :ap (into #{n} (mapcat ran) (rest n))
    :lin (into #{} (mapcat (comp ran first)) (nth n 2))
    (:le :ieq) (recur (second n))
    #{}))

(def ^:private never-throws
  "The clojure.core fns of one argument that return whatever it is."
  '#{not nil? some? true? false? boolean boolean? keyword? symbol? string? char? number?
     integer? int? map? vector? sequential? set? coll? fn?})

(def ^:private reads-a-list
  "Those that return when given a list, a vector or nil."
  '#{seq first second rest next empty? count})

(def ^:private of-integers '#{+ - * < <= > >= min max})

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
  (or (contains? '#{vector list} f)
      (and (contains? never-throws f) (= 1 (count args)))
      (and (= '= f) (= 2 (count args)) (some #(contains? #{:lit :nil} (head %)) args))
      (and (contains? reads-a-list f) (= 1 (count args)) (list-value? ctx (first args)))
      (and (if (contains? '#{inc dec} f) (= 1 (count args)) (and (contains? of-integers f) (seq args)))
           (every? #(k/int-term? ctx %) args))))

(def ^:private open-limit
  "How many definitions deep a call is opened."
  4)

(declare returns?)

(defn- keeps-throws?
  "Does normalising t leave its fn literals throwing where they did?  One
  whose body it changes may have lost a call that throws, unless the body
  returns anyway."
  [ctx calls t depth]
  (every? (fn [[_ ps body :as f]]
            (let [[_ ps* body*] (rw/normalize ctx f)]
              (or (= body* (t/subst body (zipmap ps ps*)))
                  ;; its parameters are its own, not the goal's variables
                  (returns? (update ctx :types #(apply dissoc % ps*)) calls
                            (t/subst body (zipmap ps ps*)) depth))))
          (filter #(= :fn (head %)) (t/subterms t))))

(defn- canonical-call
  "Call t with its arguments normalised, and for 2-arg = with operands in the
  canonical order equality* puts normalized calls into."
  [ctx k t]
  (let [args (mapv #(rw/normalize ctx %) (subvec t k))
        t' (into (subvec t 0 k) args)]
    (if (and (= :call (head t')) (= '= (second t')) (= 4 (count t')))
      (let [[_ _ a b] t']
        (if (or (and (= :lit (head a)) (not= :lit (head b)))
                (and (not= :lit (head a)) (not= :lit (head b))
                     (pos? (compare (pr-str a) (pr-str b)))))
          [:call '= b a]
          t'))
      t')))

(defn ran?
  "Is call t, whose first k parts are its head and name, one of calls?
  Its arguments are normalised and the call is not: unfolded, it may come
  to one of calls and have dropped another that throws on the way."
  [ctx calls k t depth]
  (let [args (subvec t k)]
    (and (seq calls)
         (contains? calls (canonical-call ctx k t))
         (every? #(keeps-throws? ctx calls % depth) args))))

(defn- vec-value?
  "Is x a Clojure vector by its form or variable type?"
  [ctx x]
  (or (= :vector (t/sq-kind x))
      (and (= :call (head x)) (contains? '#{vector vec mapv filterv subvec} (second x)))
      (and (symbol? x)
           (let [ty (get-in ctx [:types x])]
             (and (seq? ty) (= 'Vec (first ty)))))))

(defn- app-returns?
  "Does a call of the target's or the spec's f return?  Where its body
  does, unless it is recursive, when nothing here says it ends."
  [ctx calls [_ f & args] depth]
  (let [{:keys [params body recursive? vector-params]} (get-in ctx [:defs f])]
    (and body (not recursive?) (pos? depth) (= (count params) (count args))
         (or (empty? vector-params)
             (every? (fn [[p a]] (or (not (contains? vector-params p)) (vec-value? ctx a)))
                     (map vector params args)))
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
       :ap (and (every? ok? (rest t)) (ran? ctx calls 1 t depth))
       (:call :app)
       (let [[kind f & args] t]
         (and (every? ok? args)
              (or (= 'writ.prove.term/strict f)
                  (ran? ctx calls 2 t depth)
                  (if (= :call kind)
                    (returns-given? ctx f args)
                    (app-returns? ctx calls t depth)))))
       false))))
