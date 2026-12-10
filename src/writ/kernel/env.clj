(ns writ.kernel.env
  "The environment of checked declarations, and the shape of a declaration.

  A declaration (Lean's ConstantInfo) is a map.  Every one has
    :kind          :axiom :def :thm :opaque :quot :induct :ctor :rec
    :name          a writ.kernel.name Name
    :level-params  a vector of Names
    :type          an Expr
  and by kind:
    :axiom   :unsafe?
    :def     :value, :hints (:opaque, :abbrev, or a regular height, a
             positive integer), :safety (:safe :unsafe :partial), :all
    :thm     :value, :all
    :opaque  :value, :all, :unsafe?
    :quot    :quot-kind (:type :ctor :lift :ind)
    :induct  :num-params :num-indices :all :ctors :num-nested :rec?
             :reflexive? :unsafe?
    :ctor    :induct (its type's name) :cidx :num-params :num-fields :unsafe?
    :rec     :all :num-params :num-indices :num-motives :num-minors
             :rules [{:ctor name :nfields k :rhs Expr}] :k? :unsafe?
  :all is a vector of the names declared together.

  An environment is {:constants {name declaration} :quot? bool}.")

(def empty-env {:constants {} :quot? false})

(defn lookup [env nm] (get-in env [:constants nm]))

(defn lookup!
  [env nm]
  (or (lookup env nm)
      (throw (ex-info (str "unknown constant `" nm "`") {:kernel/error :unknown-constant :name nm}))))

(defn add-constant
  "env with declaration ci added; a name already declared is refused."
  [env ci]
  (when (lookup env (:name ci))
    (throw (ex-info (str "`" (:name ci) "` is already declared")
                    {:kernel/error :already-declared :name (:name ci)})))
  (assoc-in env [:constants (:name ci)] ci))

(defn enable-quot [env] (assoc env :quot? true))

(defn quot-enabled? [env] (:quot? env))
