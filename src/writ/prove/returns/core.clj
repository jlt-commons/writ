(ns writ.prove.returns.core
  "At which arguments a clojure.core fn returns, value and all it holds,
  its arguments having returned with all they hold.

  An entry answers for a call from its arguments, their types, its context
  and fn-returns?, which says whether a fn it is given returns at
  arguments of some types.  A fn with no entry is not known to return.
  Every entry is held to clojure.core by the fuzz of
  test/writ/prove_returns_fuzz_test.clj, which fails when it accepts no
  use of one."
  (:require [writ.prove.returns.infer :as infer :refer [true-at? type-of]]
            [writ.prove.returns.types :as ty]
            [writ.prove.rewrite.known :as k]
            [writ.prove.term :as t :refer [head]]))

(defn- arity [& ns]
  (fn [{:keys [args]}] (boolean (some #{(count args)} ns))))

(def ^:private any-arguments (constantly true))

(defn- both [& tests] (fn [call] (every? #(% call) tests)))

(defn- integers? [{:keys [tys]}] (every? ty/integer-type? tys))
(defn- some-argument? [{:keys [args]}] (pos? (count args)))

(defn- argument
  "A test that argument i is of a type test holds of."
  [i test]
  (fn [{:keys [tys]}] (boolean (test (nth tys i 'Any)))))

(defn- nonzero-divisor? [{:keys [ctx args]}]
  (let [d (second args)]
    (or (and (t/int-lit? d) (not= [:lit 0] d))
        (true-at? ctx [:call 'not [:call '= d [:lit 0]]]))))

(defn- readable?
  "Is a value of the type a collection, a tuple, a value of a data type or
  a string: what seq takes?"
  [{:keys [ctx tys]}]
  (let [[ty] tys]
    (or (ty/collection? ty) (ty/data? (:tenv ctx) ty) (= 'String ty))))

(defn- part?
  "Has x, a tuple or a value of a data type, an element i?"
  [ctx x i ty]
  (let [literal (when (t/int-lit? i) (second i))]
    (cond (and literal (ty/tuple-type? ty)) (< -1 literal (dec (count ty)))
          (not (ty/data? (:tenv ctx) ty)) false
          (= 0 literal) true
          :else (or (some? (k/term-type ctx [:call 'nth x i]))
                    (and literal (pos? literal) (some? (infer/field-type ctx x literal)))))))

(defn- nth-returns? [{:keys [ctx args tys]}]
  (let [[x i] args, [ty i-ty] tys]
    (case (count args)
      2 (cond (not (ty/integer-type? i-ty)) false
              (= 'Nil ty) true
              (ty/sequence? ty) (and (true-at? ctx [:call '<= [:lit 0] i])
                                     (true-at? ctx [:call '< i [:call 'count x]]))
              :else (part? ctx x i ty))
      3 (and (ty/integer-type? i-ty) (or (ty/sequence? ty) (ty/data? (:tenv ctx) ty)))
      false)))

(defn- over-elements
  "Does the fn a call maps over a collection return at each element?"
  [{:keys [args tys fn-returns?]}]
  (fn-returns? (first args) [(ty/elem (second tys))] (second args)))

(defn- mapcat-returns? [{:keys [ctx args tys] :as call}]
  (and (over-elements call)
       (ty/collection? (infer/fn-type ctx (first args) [(ty/elem (second tys))]))))

(defn- reduce-returns? [{:keys [ctx args tys fn-returns?]}]
  (let [[f _ coll] args]
    (fn-returns? f [(infer/call-type ctx 'reduce args) (ty/elem (nth tys 2))] coll)))

(defn- apply-returns? [{:keys [ctx args tys]}]
  (let [[f coll] args, ty (second tys)]
    (and (= :cfn (head f)) (ty/sequence? ty) (ty/integer-type? (ty/elem ty))
         (or (contains? '#{+ *} (second f))
             (and (contains? '#{< <= > >= max min} (second f)) (true-at? ctx [:call 'seq coll]))))))

(defn- entries
  "A table giving each of fs the entry."
  [fs entry]
  (zipmap fs (repeat entry)))

(def returning
  "clojure.core fn -> whether a call of it returns, given {:ctx :args :tys
  :fn-returns?}."
  (merge
    (entries '[str list vector hash-set writ.prove.term/strict] any-arguments)
    (entries '[not nil? some? true? false? boolean boolean? keyword? symbol? string? char? number?
               integer? map? vector? sequential? set? fn? identity]
             (arity 1))
    (entries '[= not= writ.prove.term/same] (arity 2))
    (entries '[pos? neg? zero? even? odd? abs inc dec] (both (arity 1) integers?))
    (entries '[+ *] integers?)
    (entries '[- < <= > >= min max] (both some-argument? integers?))
    (entries '[quot rem mod] (both (arity 2) integers? nonzero-divisor?))
    (entries '[seq first second rest next empty? count last reverse distinct vec] (both (arity 1) readable?))
    (entries '[keys vals] (both (arity 1) (argument 0 ty/mapping?)))
    (entries '[hash-map array-map] #(even? (count (:args %))))
    (entries '[take drop] (both (arity 2) (argument 0 ty/integer-type?) (argument 1 ty/collection?)))
    (entries '[map mapv filter filterv remove keep every? some not-any?]
             (both (arity 2) (argument 1 ty/collection?) over-elements))
    {'nth nth-returns?
     'get (arity 2 3)
     'contains? (both (arity 2) (argument 0 ty/mapping?))
     'assoc (both #(odd? (count (:args %))) #(< 1 (count (:args %))) (argument 0 ty/mapping?))
     'dissoc (both some-argument? (argument 0 ty/mapping?))
     'merge (fn [{:keys [tys]}] (every? ty/mapping? tys))
     'set (both (arity 1) (argument 0 ty/collection?))
     'cons (both (arity 2) (argument 1 ty/collection?))
     'concat (fn [{:keys [tys]}] (every? ty/collection? tys))
     'conj (both some-argument? (argument 0 ty/sequence?))
     'range (both (arity 1 2) integers?)
     'repeat (both (arity 2) (argument 0 ty/integer-type?))
     'sort (both (arity 1) (argument 0 ty/sequence?)
                 (argument 0 #(contains? '#{Int Nat String Keyword None} (ty/elem %))))
     'mapcat (both (arity 2) (argument 1 ty/collection?) mapcat-returns?)
     'reduce (both (arity 3) (argument 2 ty/collection?) reduce-returns?)
     'apply (both (arity 2) apply-returns?)}))

(defn returns?
  "Does a call of clojure.core's f return under ctx?  fn-returns? is asked,
  of a fn as a term, the types of its arguments and the collection the last
  comes from, whether that returns."
  [ctx f args fn-returns?]
  (if-let [entry (get returning f)]
    (boolean (entry {:ctx ctx :args (vec args) :fn-returns? fn-returns?
                     :tys (mapv #(if (contains? #{:fn :cfn :dfn} (head %)) 'Any (type-of ctx %)) args)}))
    false))
