(ns writ.lean.export
  "Writing declarations as a lean4export NDJSON export (format 3.1.0), the format
  writ.kernel.export reads: the closure of some constants of an environment beyond a base
  environment, each after what it uses, so writ's kernel can admit the export on top of the
  base and check every declaration again.

  Untrusted: whatever this writes is read back by writ.kernel.export and admitted by the
  kernel; a wrong export is refused there, never believed."
  (:require [clojure.data.json :as json]
            [clojure.string :as str]
            [writ.kernel.env :as kenv]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n])
  (:import [java.util HashMap IdentityHashMap]))

(defn- writer []
  {:out (StringBuilder.)
   :names (HashMap.) :levels (HashMap.) :exprs (HashMap.)
   :next {:in (atom 1) :il (atom 1) :ie (atom 0)}})

(defn- emit! [w m]
  (.append ^StringBuilder (:out w) (json/write-str m))
  (.append ^StringBuilder (:out w) "\n"))

(defn- fresh! [w k] (let [a (get-in w [:next k]) i @a] (swap! a inc) i))

(defn- name-id [w nm]
  (if (n/anonymous? nm)
    0
    (or (.get ^HashMap (:names w) nm)
        (let [pre (name-id w (n/prefix nm))
              i (fresh! w :in)]
          (emit! w (if (n/str? nm)
                     {"in" i "str" {"pre" pre "str" (n/string nm)}}
                     {"in" i "num" {"pre" pre "i" (n/number nm)}}))
          (.put ^HashMap (:names w) nm i)
          i))))

(defn- level-id [w lv]
  (if (= l/ZERO (l/tag lv))
    0
    (or (.get ^HashMap (:levels w) lv)
        (let [rec (condp = (l/tag lv)
                    l/SUCC {"succ" (level-id w (l/pred lv))}
                    l/MAX {"max" [(level-id w (l/lhs lv)) (level-id w (l/rhs lv))]}
                    l/IMAX {"imax" [(level-id w (l/lhs lv)) (level-id w (l/rhs lv))]}
                    l/PARAM {"param" (name-id w (l/param-name lv))}
                    (throw (ex-info "a level metavariable has no export" {:level lv})))
              i (fresh! w :il)]
          (emit! w (assoc rec "il" i))
          (.put ^HashMap (:levels w) lv i)
          i))))

(def ^:private binder-infos
  {:default "default" :implicit "implicit" :strict-implicit "strictImplicit" :inst-implicit "instImplicit"})

(defn- expr-id [w x]
  (or (.get ^HashMap (:exprs w) x)
      (let [binder (fn [] {"name" (name-id w (e/binder-name x)) "type" (expr-id w (e/binder-type x))
                           "body" (expr-id w (e/binder-body x))
                           "binderInfo" (get binder-infos (e/binder-info x) "default")})
            rec (condp = (e/tag x)
                  e/BVAR {"bvar" (e/bvar-idx x)}
                  e/SORT {"sort" (level-id w (e/sort-level x))}
                  e/CONST {"const" {"name" (name-id w (e/const-name x))
                                    "us" (mapv #(level-id w %) (e/const-levels x))}}
                  e/APP {"app" {"fn" (expr-id w (e/app-fn x)) "arg" (expr-id w (e/app-arg x))}}
                  e/LAM {"lam" (binder)}
                  e/PI {"forallE" (binder)}
                  e/LET {"letE" {"name" (name-id w (e/binder-name x)) "type" (expr-id w (e/let-type x))
                                 "value" (expr-id w (e/let-value x)) "body" (expr-id w (e/let-body x))
                                 "nondep" (e/let-nondep? x)}}
                  e/NAT {"natVal" (str (e/lit-value x))}
                  e/STR {"strVal" (e/lit-value x)}
                  e/PROJ {"proj" {"typeName" (name-id w (e/proj-struct-name x)) "idx" (e/proj-idx x)
                                  "struct" (expr-id w (e/proj-struct x))}}
                  (throw (ex-info "an expression with no export (metadata, a free or meta variable)"
                                  {:tag (e/tag x)})))
            i (fresh! w :ie)]
        (emit! w (assoc rec "ie" i))
        (.put ^HashMap (:exprs w) x i)
        i)))

(defn- names [w ns] (mapv #(name-id w %) ns))

(defn- base-fields [w ci]
  {"name" (name-id w (:name ci)) "levelParams" (names w (:level-params ci)) "type" (expr-id w (:type ci))})

(defn- hints [h]
  (cond (= :opaque h) "opaque" (= :abbrev h) "abbrev" :else {"regular" h}))

(defn- decl-record [w ci]
  (case (:kind ci)
    :def {"def" (assoc (base-fields w ci) "value" (expr-id w (:value ci)) "hints" (hints (:hints ci))
                       "safety" (name (:safety ci)) "all" (names w (:all ci)))}
    :thm {"thm" (assoc (base-fields w ci) "value" (expr-id w (:value ci)) "all" (names w (:all ci)))}
    :opaque {"opaque" (assoc (base-fields w ci) "value" (expr-id w (:value ci)) "all" (names w (:all ci))
                             "isUnsafe" (boolean (:unsafe? ci)))}
    :axiom {"axiom" (assoc (base-fields w ci) "isUnsafe" (boolean (:unsafe? ci)))}
    (throw (ex-info "a declaration this writer does not export" {:kind (:kind ci) :name (:name ci)}))))

(defn- group-record [w {:keys [types ctors recs]}]
  {"inductive"
   {"types" (mapv (fn [t] (assoc (base-fields w t) "numParams" (:num-params t) "numIndices" (:num-indices t)
                                 "all" (names w (:all t)) "ctors" (names w (:ctors t))
                                 "numNested" (:num-nested t 0) "isRec" (boolean (:rec? t))
                                 "isReflexive" (boolean (:reflexive? t)) "isUnsafe" (boolean (:unsafe? t))))
                  types)
    "ctors" (mapv (fn [c] (assoc (base-fields w c) "induct" (name-id w (:induct c)) "cidx" (:cidx c)
                                 "numParams" (:num-params c) "numFields" (:num-fields c)
                                 "isUnsafe" (boolean (:unsafe? c))))
                  ctors)
    "recs" (mapv (fn [r] (assoc (base-fields w r) "all" (names w (:all r)) "numParams" (:num-params r)
                                "numIndices" (:num-indices r) "numMotives" (:num-motives r)
                                "numMinors" (:num-minors r)
                                "rules" (mapv (fn [{:keys [ctor nfields rhs]}]
                                                {"ctor" (name-id w ctor) "nfields" nfields "rhs" (expr-id w rhs)})
                                              (:rules r))
                                "k" (boolean (:k? r)) "isUnsafe" (boolean (:unsafe? r))))
                 recs)}})

(defn- group-of
  "The inductive group a type, constructor or recursor of env belongs to, as an export item."
  [env ci]
  (let [type-name (case (:kind ci)
                    :induct (:name ci)
                    :ctor (:induct ci)
                    :rec (first (:all ci)))
        t (kenv/lookup! env type-name)
        d {:types (mapv (fn [tn] {:name tn :ctors (mapv (fn [c] {:name c}) (:ctors (kenv/lookup! env tn)))})
                        (:all t))}
        consts (ind/generated-constants env d)]
    {:kind :inductive-group
     :types (filterv #(= :induct (:kind %)) consts)
     :ctors (filterv #(= :ctor (:kind %)) consts)
     :recs (filterv #(= :rec (:kind %)) consts)}))

(defn- const-names
  "The constant names expression x mentions."
  [x]
  (let [seen (IdentityHashMap.) acc (java.util.HashSet.)]
    (letfn [(walk [x]
              (when-not (.containsKey seen x)
                (.put seen x true)
                (cond
                  (e/const? x) (.add acc (e/const-name x))
                  (e/app? x) (do (walk (e/app-fn x)) (walk (e/app-arg x)))
                  (or (e/lam? x) (e/pi? x)) (do (walk (e/binder-type x)) (walk (e/binder-body x)))
                  (e/let? x) (do (walk (e/let-type x)) (walk (e/let-value x)) (walk (e/let-body x)))
                  (e/mdata? x) (walk (e/mdata-expr x))
                  (e/proj? x) (walk (e/proj-struct x)))))]
      (walk x)
      (set acc))))

(defn- item-exprs [item]
  (if (= :inductive-group (:kind item))
    (concat (map :type (concat (:types item) (:ctors item) (:recs item)))
            (mapcat #(map :rhs (:rules %)) (:recs item)))
    (keep identity [(:type item) (:value item)])))

(defn- item-names [item]
  (if (= :inductive-group (:kind item))
    (set (map :name (concat (:types item) (:ctors item) (:recs item))))
    #{(:name item)}))

(defn closure
  "The export items, in dependency order, of the constants `roots` (Names) of env and of what
  they use, leaving out every constant of base-env."
  [env base-env roots]
  (let [done (java.util.HashSet.) out (java.util.ArrayList.)]
    (letfn [(visit [nm]
              (when-not (or (.contains done nm) (kenv/lookup base-env nm))
                (let [ci (kenv/lookup! env nm)
                      item (if (#{:induct :ctor :rec} (:kind ci)) (group-of env ci) ci)
                      own (item-names item)]
                  (doseq [x own] (.add done x))
                  (doseq [x (item-exprs item), c (const-names x) :when (not (contains? own c))]
                    (visit c))
                  (.add out item))))]
      (doseq [r roots] (visit r))
      (vec out))))

(defn write
  "The NDJSON export of items (as `closure` gives them)."
  [items]
  (let [w (writer)]
    (emit! w {"meta" {"format" {"version" "3.1.0"} "exporter" {"name" "writ.lean.export"}}})
    (doseq [item items]
      (let [rec (if (= :inductive-group (:kind item)) (group-record w item) (decl-record w item))]
        (emit! w rec)))
    (str (:out w))))

(defn export
  "The NDJSON export of the constants named `roots` (strings or Names) of env and everything
  they use beyond base-env."
  [env base-env roots]
  (write (closure env base-env (map #(if (string? %) (n/from-string %) %) roots))))

(defn line-count [s] (count (str/split-lines s)))
