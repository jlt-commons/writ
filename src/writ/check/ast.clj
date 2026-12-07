(ns writ.check.ast
  "AST walking and naming helpers shared by the annotation checker and its
  descent rule."
  (:require [clojure.string]))

(defn fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn qname-of [p] (if (symbol? p) (symbol (clojure.core/name p)) p))

;; --- AST walking ---------------------------------------------------------

(defn ast-children [ast]
  (case (:op ast)
    :if [(:test ast) (:then ast) (:else ast)]
    :do (conj (:stmts ast) (:ret ast))
    :let (conj (mapv second (:bindings ast)) (:body ast))
    :loop (conj (mapv second (:bindings ast)) (:body ast))
    :fn [(:body ast)]
    :invoke (conj (:args ast) (:fn ast))
    :recur (:args ast)
    :case (conj (mapv :body (:clauses ast)) (:scrut ast) (:default ast))
    :vec (:items ast)
    :set (:items ast)
    :map (concat (:keys ast) (:vals ast))
    []))

(defn walk-ast [ast f]
  (f ast)
  (doseq [c (ast-children ast)] (when (map? c) (walk-ast c f))))

(defn ref? [x] (and (map? x) (= :ref (:op x))))

(defn display
  "A binder's name as the programmer wrote it: uniquify's suffix removed."
  [s]
  (if (symbol? s) (symbol (clojure.string/replace (name s) #"__\d+$" "")) s))

(defn gensym?
  "A name a macro made up (doseq's `G__1`, a syntax-quoted `x__auto__`),
  which the programmer never wrote and cannot find in their code."
  [s]
  (and (symbol? s) (boolean (re-find #"^G__\d+$|__auto__" (name (display s))))))

(defn named-fns [ast]
  (let [acc (atom [])]
    (walk-ast ast (fn [n] (when (and (= :fn (:op n)) (:name n)) (swap! acc conj n))))
    @acc))
