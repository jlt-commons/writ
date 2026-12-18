(ns writ.lean.clj-model-values-test
  "The value codecs a law's bound values cross into the model by
  (writ.lean.clj-model.boundary/value-codec, writ.lean.clj-model.laws/value-desc): for each
  type, values drawn by writ's own generator are read as a term of the codec's kernel type,
  the kernel evaluates the encoder on it, and the encoding must be the value (strict =, a map
  of at most 8 entries in its order; a record is open, its other entries a last part, in a map
  whose order the model does not claim), and the model's ops on it must agree with Jolt's on
  the value. So the codec's image takes in what writ draws, and the model reads it as Jolt does."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [clojure.test.check.generators :as gen]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model-support :as s]
            [writ.spec.gen :as wgen]))

(use-fixtures :once s/setup)

(defn- some-t [ty x] (list 'Option.some ty x))
(defn- none-t [ty] (list 'Option.none ty))
(defn- pair-t [a b x y] (list 'Prod.mk a b x y))
(defn- list-t [ty xs] (reduce (fn [acc x] (list 'List.cons ty x acc)) (list 'List.nil ty) (reverse xs)))

(defn- prod-ty [tys] (reduce (fn [acc t] (list 'Prod t acc)) (reverse tys)))

(defn- prod-t [tys xs]
  (if (= 1 (count xs))
    (first xs)
    (pair-t (first tys) (prod-ty (rest tys)) (first xs) (prod-t (rest tys) (rest xs)))))

(declare kterm)

(defn- elem-terms [d xs] (mapv #(kterm d %) xs))

(defn kterm
  "The kernel term, of the codec's kernel type, of Clojure value v drawn for descriptor d."
  [d v]
  (let [c (b/value-codec d)]
    (case (first d)
      :scalar (case (nth d 2)
                ("CljM.encKw") (subs (str v) 1)
                ("CljM.encSym") (str v)
                ;; any value: the model's own encoding of it
                ("CljM.encAny") (list 'CljM.AnyV.mk (m/encode v))
                (m/encode-typed v (:ty c)))
      :opt (let [ci (b/value-codec (second d))]
             (if (nil? v) (none-t (:ty ci)) (some-t (:ty ci) (kterm (second d) v))))
      :tuple (let [ds (rest d)]
               (prod-t (map #(:ty (b/value-codec %)) ds) (map kterm ds v)))
      :record (let [fs (second d)
                    tys (map (fn [[_ fd opt?]] (let [t (:ty (b/value-codec fd))]
                                                 (if opt? (list 'Option (list 'Option t)) t)))
                             fs)
                    xs (map (fn [[k fd opt?] ty]
                              (if opt?
                                (let [inner (second ty)]
                                  (cond (not (contains? v k)) (none-t inner)
                                        (nil? (get v k)) (some-t inner (none-t (second inner)))
                                        :else (some-t inner (some-t (second inner) (kterm fd (get v k))))))
                                (kterm fd (get v k))))
                            fs tys)]
                (if (= :closed (nth d 2 nil))
                  (prod-t tys xs)
                  ;; an open record: its other entries, a map, the last part
                  (prod-t (concat tys ['CljM.V])
                          (concat xs [(m/encode (apply dissoc v (map first fs)))]))))
      :list (let [et (:ty (b/value-codec (second d)))
                  rt (list 'Prod 'Bool (list 'Prod 'Bool (list 'List et)))
                  xs (list-t et (elem-terms (second d) v))
                  [a b'] (cond (vector? v) [true false] (list? v) [false true] :else [false false])]
              (if (nil? v)
                (none-t rt)
                (some-t rt (pair-t 'Bool (second (rest rt)) a (pair-t 'Bool (list 'List et) b' xs)))))
      (:vec :plist :lseq :set) (list-t (second (:ty c)) (elem-terms (second d) (seq v)))
      :map (let [[_ dk dv] d
                 [kt vt] [(:ty (b/value-codec dk)) (:ty (b/value-codec dv))]]
             (list-t (list 'Prod kt vt) (map (fn [[k x]] (pair-t kt vt (kterm dk k) (kterm dv x))) v)))
      :index (list-t (:ty (b/value-codec (nth d 2))) (map #(kterm (nth d 2) %) (vals v)))
      :tagvec (let [[_ dh de] d]
                (pair-t (:ty (b/value-codec dh)) (list 'List (:ty (b/value-codec de)))
                        (kterm dh (first v)) (list-t (:ty (b/value-codec de)) (elem-terms de (rest v)))))
      :data (let [[_ _ ctors] d
                  [k & fs] v
                  [cn fds] (first (filter #(= (name k) (first %)) ctors))]
              (list* (symbol (str (:ty c) "." cn))
                     (map (fn [fd x] (if (= [:self] fd) (kterm d x) (kterm fd x))) fds fs))))))

(defn- enc-value
  "The kernel's encoding of v at d: {:some edn}."
  [d v]
  (let [c (b/value-codec d)]
    (m/evaluate (list 'Option.some (list (symbol (:enc c)) (kterm d v))))))

(defn- model-op
  "The model op `op` on the encoding of v at d (and Clojure values `more`)."
  [op d v & more]
  (let [c (b/value-codec d)]
    (m/evaluate (list* (symbol op) (list (symbol (:enc c)) (kterm d v)) (map m/encode more)))))

(def ^:private tenv
  {'Shape {:ctors {'circle {:fields ['Nat]} 'rect {:fields ['Nat 'Int]}} :params []}
   'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}})

(def ^:private types
  "Types, each with values writ draws."
  '[Double Keyword Symbol Any Any! (Vec Any) (Map Keyword Any!) {:a Any :b (Opt Any!)}
    (Vec Keyword) (List {:id Nat :tag Keyword}) (List (Tuple Int String)) (Vec (List Int))
    (List (Opt Int)) (Vec Shape) (Map Keyword Int) (Map String (Vec Int)) (Map Int {:a Bool :b (Opt String)})
    (Set Int) (Set Keyword) (Set (Tuple Int Keyword)) (Map (Tuple Nat String) Int) (Index :id {:id Int :name String}) Tree
    {:a Int :b Int :c Int :d Int :e Int :f Int :g Int :h Int :i (Opt Int)}])

(defn- samples
  "n values of t, drawn as a law's are: a record now and then with a key it does not name."
  [t n]
  (gen/sample (binding [wgen/*other-keys* true] (wgen/type->gen t tenv)) n))

(deftest encodings-are-the-values-writ-draws
  (doseq [t types
          :let [d (kl/value-desc t tenv)]
          v (samples t 20)]
    (let [r (enc-value d v)]
      (is (m/strict= v (:some r)) (str (pr-str t) " " (pr-str v) " → " (pr-str r))))))

(deftest the-model-reads-them-as-jolt-does
  (doseq [t types
          :let [d (kl/value-desc t tenv)]
          v (samples t 20)
          [op f more] [["CljM.seq" seq []] ["CljM.count" count []] ["CljM.first" first []]
                       ["CljM.vec" vec []] ["CljM.eq" = [v]]
                       ["CljM.keywordQ" keyword? []] ["CljM.stringQ" string? []] ["CljM.numberQ" number? []]
                       ["CljM.integerQ" integer? []] ["CljM.vectorQ" vector? []] ["CljM.mapQ" map? []]
                       ["CljM.setQ" set? []] ["CljM.collQ" coll? []] ["CljM.symbolQ" symbol? []]
                       ["CljM.sequentialQ" sequential? []] ["CljM.recordQ" record? []] ["CljM.nilQ" nil? []]]
          :when (not (and (number? v) (#{"CljM.seq" "CljM.first" "CljM.vec"} op)))
          :when (not (and (keyword? v) (#{"CljM.seq" "CljM.first" "CljM.vec" "CljM.count"} op)))
          :when (not (and (symbol? v) (#{"CljM.seq" "CljM.first" "CljM.vec" "CljM.count"} op)))]
    (is (m/agree? (apply model-op op d v more) #(apply f v more))
        (str op " " (pr-str t) " " (pr-str v)))))

(deftest maps-and-sets-claim-no-order-they-do-not-have
  (testing "a set of 2+ elements and a map of 9+ entries seq in an order the model does not claim"
    (let [d (kl/value-desc '(Set Int) tenv)]
      (is (nil? (model-op "CljM.first" d #{1 2 3})))
      (is (m/strict= 1 (:some (model-op "CljM.first" d #{1})))))
    (let [d (kl/value-desc '(Map Int Int) tenv)
          big (into {} (map vector (range 9) (range 9)))]
      (is (nil? (model-op "CljM.first" d big)))
      (is (some? (model-op "CljM.count" d big)))))
  (testing "repeated keys and elements in the kernel's list collapse, so every encoding is a value"
    (let [d (kl/value-desc '(Map Int Int) tenv)
          c (b/value-codec d)
          kv (fn [k x] (pair-t 'Int 'Int (m/encode-typed k 'Int) (m/encode-typed x 'Int)))
          r (m/evaluate (list 'Option.some (list (symbol (:enc c)) (list-t '(Prod Int Int) [(kv 1 1) (kv 2 2) (kv 1 3)]))))]
      (is (= {1 3 2 2} (:some r))))
    (let [d (kl/value-desc '(Set (Tuple Int Keyword)) tenv)
          c (b/value-codec d)]
      (is (= #{[1 :a] [1 :b] [2 :a]}
             (:some (m/evaluate (list 'Option.some (list (symbol (:enc c)) (kterm [:vec (second d)] [[1 :a] [1 :a] [1 :b] [2 :a]]))))))
          "tuples are equal part by part"))
    (let [d (kl/value-desc '(Set Int) tenv)
          c (b/value-codec d)
          r (m/evaluate (list 'Option.some (list (symbol (:enc c)) (list-t 'Int (map #(m/encode-typed % 'Int) [1 2 1])))))]
      (is (= #{1 2} (:some r)))
      (is (= 2 (:some (m/evaluate (list 'CljM.count (list (symbol (:enc c)) (list-t 'Int (map #(m/encode-typed % 'Int) [1 2 1])))))))))))

(deftest any-takes-in-the-tagged-vectors-the-code-s-keywords-make
  (let [tenv* (assoc tenv :writ.spec/seeds {'Any #{:go :stop 0 1 2}})
        d (kl/value-desc 'Any tenv*)
        vs (gen/sample (wgen/type->gen 'Any tenv*) 40)]
    (is (some #(and (vector? %) (keyword? (first %))) vs) "the sample has a tagged vector")
    (doseq [v vs]
      (is (m/strict= v (:some (enc-value d v))) (pr-str v)))))

(def ^:private grid
  "Values at the edges of Jolt's data: NaN, the infinities, nil, empty and nested
  collections, records, maps of 9+ entries, and NaN deep inside them."
  [##NaN ##Inf ##-Inf -0.0 0.0 1.5 nil true false 0 -7 12345678901234567890 "" "ab" \c :k :a/b 'sym 'a/s
   [] () #{} {} [nil] '(1 [2]) #{:a [1 2]} {:a nil "b" [1] 3 #{}}
   (wgen/->Drawn 1 {:x [##NaN]}) (wgen/->Drawn (wgen/->Drawn nil []) #{##Inf})
   [##NaN] {:n ##NaN} #{[##-Inf] ##NaN} (into {} (map vector (range 9) (repeat ##NaN)))
   (into {} (map vector (range 12) (range 12))) (into #{} (range 10))
   {:deep [{:a (list {:b #{(wgen/->Drawn ##NaN -0.0)}})}]}])

(deftest any-takes-in-every-value-on-the-grid
  ;; writ-c7d.124: Any's codec took integers, strings, keywords and vectors of them alone.
  ;; Any's takes in a NaN too: a stronger claim than writ's draws need
  (doseq [t '[Any Any!]
          :let [d (kl/value-desc t tenv)]
          v grid]
    (is (m/strict= v (:some (enc-value d v))) (str t " " (pr-str v)))))

(deftest a-type-predicate-answers-on-a-record
  ;; a value of Any may be a record: (keyword? r) was no claim, so no law over Any that asks
  ;; what kind a value is could be checked
  (let [d (kl/value-desc 'Any tenv)
        r (wgen/->Drawn 1 [2])]
    (doseq [[op f] [["CljM.keywordQ" keyword?] ["CljM.stringQ" string?] ["CljM.numberQ" number?]
                    ["CljM.intQ" int?] ["CljM.integerQ" integer?] ["CljM.vectorQ" vector?]
                    ["CljM.mapQ" map?] ["CljM.setQ" set?] ["CljM.collQ" coll?] ["CljM.symbolQ" symbol?]
                    ["CljM.sequentialQ" sequential?] ["CljM.seqQ" seq?] ["CljM.listQ" list?]
                    ["CljM.booleanQ" boolean?] ["CljM.charQ" char?] ["CljM.trueQ" true?] ["CljM.falseQ" false?]
                    ["CljM.recordQ" record?] ["CljM.mapEntryQ" map-entry?]]]
      (is (= {:some (f r)} (model-op op d r)) op))))
