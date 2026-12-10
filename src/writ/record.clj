(ns writ.record
  "A defrecord of fields, read as the fns it defines.

    (defrecord Point [x y])

  is read, by the static rules and the types, as

    (defn ->Point [x y] {:x x :y y})
    (defn map->Point [m] m)

  so a record is checked as the map record type of its fields: built by
  its constructors, read with (:x p) and get, changed with assoc.  A spec
  gives the fields their types with `record-type`, which signs both fns.

  The prover is not given these defns: a record is never equal to a map
  built afresh, and dissoc of a field leaves a plain map, which a map
  literal does not model.  To the prover the constructors are calls it
  does not unfold.

  A defrecord with methods or protocols is refused, as is the record's
  class used by name, (Point. 1 2) or (instance? Point p), and a field
  read through interop, (.x p): writ reads none of those.")

(defn- fail! [& msg]
  (throw (ex-info (str "Writ: " (apply str msg)) {:writ/error true})))

(defn defrecord-form? [f]
  (and (seq? f) (= 'defrecord (first f))))

(defn record-parts
  "{:name R :fields [sym]} of a defrecord of fields only."
  [f]
  (let [[_ nm fields & more] f]
    (when-not (and (symbol? nm) (vector? fields) (every? simple-symbol? fields))
      (fail! "`defrecord` is (defrecord Name [field ...]), had: " (pr-str f)))
    (when (seq more)
      (fail! "`defrecord " nm "` has methods or protocols; writ reads a defrecord of fields only"))
    {:name nm :fields fields}))

(defn records
  "{R [field ...]} of the defrecords among forms."
  [forms]
  (into {} (for [f forms :when (defrecord-form? f)
                 :let [{:keys [name fields]} (record-parts f)]]
             [name fields])))

(defn constructor-names
  "The fns a defrecord R defines: ->R and map->R."
  [r]
  [(symbol (str "->" r)) (symbol (str "map->" r))])

(defn expand-forms
  "forms with each defrecord read as its constructors, in its place."
  [forms]
  (if (not-any? defrecord-form? forms)
    forms
    (vec (mapcat (fn [f]
                   (if (defrecord-form? f)
                     (let [{:keys [name fields]} (record-parts f)
                           [ctor from-map] (constructor-names name)]
                       [(list 'defn ctor fields (into {} (map (fn [s] [(keyword s) s])) fields))
                        (list 'defn from-map '[m] 'm)])
                     [f]))
                 forms))))
