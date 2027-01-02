(ns writ.lean.clj-model.built
  "Refinements whose values a fn of the spec makes, `(refine R [x Base] pred {:build f})`, in
   the kernel route (writ.lean.clj-model.laws). The runtime check of a value of R is Base's
   check and pred; `f` only helps the generator, so a law is stated over every value of the
   model's cases of Base that satisfies pred. That covers what `f` makes only while each
   value Base's check takes is one of those cases, which `refusal` decides."
  (:require [clojure.string :as str]
            [writ.kind :as kind]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.sources :as sources]
            [writ.lean.clj-model.translate :as tr]
            [writ.spec.prop :refer [data-decl plain refinement]]
            [writ.type-rep :as type-rep]))

(defn record-built?
  "Is refinement r a defrecord's record type (writ.spec/record-type): its values `(map->R m)`
   of its base's values m (writ.spec.fit draws them so, and moves an integer inside one, which
   is map->R of the base value moved the same way)?"
  [r]
  (and (:record r) (symbol? (:build r)) (= (str "map->" (:name r)) (name (:build r)))))

(defn- unsafe-type [t head tenv]
  (cond
    (type-rep/float-type? t) "Double/Float (its values may be 32-bit floats)"
    ('#{Keyword Symbol} t) (str t " (may include non-round-trippable names)")
    (type-rep/any-type? t) "Any"
    (or (= 'Fn t) (= '-> head)) "a function type"
    (data-decl t tenv) "a data type (namespaced constructor keywords)"
    ('#{Vec Tuple & List} head) (str "a sequence/vector type (" head ", which may include map entries or seqs)")
    (= 'Set head) "a Set type"
    ('#{Map Index} head) (str "an ordered map codec (" head ")")
    :else (str "an unsupported :build base type (" (pr-str t) ")")))

(defn- unsafe-reason
  "Why type `t` cannot be the base of a built refinement, or nil: only the scalars of
   type-rep's :build-base?, round-trippable literals, refinements over such types, records of
   them, and Opt and Or of them can."
  [t tenv seen]
  (let [t (plain t)
        head (when (seq? t) (first t))
        r (refinement t tenv)]
    (cond
      r (cond (seen t) "a cyclic refinement"
              (or (:record r) (record-built? r)) "a defrecord type"
              :else (unsafe-reason (:base r) tenv (conj seen t)))
      (type-rep/build-base? t) nil
      (kind/literal-type? t)
      (when (and (keyword? t) (not (m/round-trippable-kw? t))) "a non-round-trippable keyword literal")
      (map? t) (some #(unsafe-reason % tenv seen) (vals t))
      ('#{Opt Or} head) (some #(unsafe-reason % tenv seen) (rest t))
      :else (unsafe-type t head tenv))))

(defn- has-record?
  "Does type `t` (through refinements) contain a record type?"
  [t tenv seen]
  (let [t (plain t)
        r (when-not (seen t) (refinement t tenv))]
    (cond r (has-record? (:base r) tenv (conj seen t))
          (map? t) true
          (seq? t) (boolean (some #(has-record? % tenv seen) (rest t)))
          :else false)))

(defn- check-body!
  "Throw when model term `body` makes a defrecord."
  [body]
  (when (some '#{CljM.V.vrec CljM.mapToRec} (tree-seq coll? seq body))
    (throw (ex-info "the builder makes a defrecord" {}))))

(defn- checking-call-var
  "A translation's :call-var that checks the source of each fn called (`check-body!`), once an
   arity, and models the call as nil."
  [seen]
  (fn call-var [v form]
    (if-let [{src :form sns :ns} (callees/inline-source v)]
      (fn [atoms]
        (let [k [v (count atoms)]]
          (when-not (@seen k)
            (vswap! seen conj k)
            (check-body! (:body (tr/translate src sns nil {:arity (count atoms) :call-var call-var}))))
          '(Option.some CljM.V.vnil)))
      (tr/refuse! :no-source form))))

(defn- plain-builder?
  "Does refinement r's builder, read in its spec (`spec-ns`, or the one that defines r),
   translate with everything it calls, none of it making a defrecord? A map it makes is then
   a plain one."
  [r spec-ns]
  (let [b (:build r)
        nsym (or (:spec-ns r) spec-ns)
        v (when (and (symbol? b) nsym (find-ns nsym))
            (try (ns-resolve (the-ns nsym) b) (catch Exception _ nil)))]
    (boolean
     (when (and (var? v) (not (:macro (meta v))) (fn? @v))
       (try
         (binding [callees/*find-source* (or callees/*find-source* sources/find-source)
                   ;; a shared constant is defined in the kernel on use: read it plain
                   callees/*find-constant* (let [f (or callees/*find-constant* sources/find-constant)]
                                             (fn [cv] (some-> (f cv) (dissoc :shared))))]
           (check-body! (:body (tr/translate (list 'fn '[x__] (list b 'x__)) nsym nil
                                             {:arity 1 :call-var (checking-call-var (volatile! #{}))})))
           true)
         (catch Exception _ false))))))

(defn refusal
  "Why the model's cases of refinement r's base may miss a value r's :build makes, or nil (nil
   when r has none)."
  [r tenv spec-ns]
  (when (:build r)
    (let [by (str "a refinement built by " (:build r) " over ")]
      (if (record-built? r)
        (str "a defrecord refinement `" (:name r) "` inside a compound value")
        (if-let [why (unsafe-reason (:base r) tenv #{})]
          (str by why)
          (when (and (has-record? (:base r) tenv #{}) (not (plain-builder? r spec-ns)))
            (str by "a record/map (builder must translate cleanly with no defrecords or interop)")))))))
