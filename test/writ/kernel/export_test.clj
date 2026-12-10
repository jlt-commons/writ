(ns writ.kernel.export-test
  "Reading lean4export NDJSON: fixtures/Nat.add_succ.ndjson is the export
  of Nat.add_succ and its dependencies (from Ansatz, Apache 2.0)."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.kernel.export :as x]
            [writ.kernel.init-env :as init]
            [writ.kernel.expr :as e]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]))

(def fixture "test/writ/kernel/fixtures/Nat.add_succ.ndjson")

(defn- read-str [s] (vec (x/read-declarations (java.io.StringReader. s))))

(defn- flatten-groups [ds]
  (mapcat #(if (= :inductive-group (:kind %)) (concat (:types %) (:ctors %) (:recs %)) [%]) ds))

(defn- by-name [ds] (into {} (map (juxt (comp str :name) identity)) (flatten-groups ds)))

(deftest nat-add-succ-parses
  (let [ds (x/read-file fixture)
        m (by-name ds)]
    (testing "names and kinds"
      (is (= {"Nat" :induct "Nat.zero" :ctor "Nat.succ" :ctor "Nat.rec" :rec
              "Nat.add" :def "Nat.add_succ" :thm "Eq" :induct "Eq.refl" :ctor
              "instHAdd" :def "rfl" :def}
             (into {} (map (fn [k] [k (:kind (m k))]))
                   ["Nat" "Nat.zero" "Nat.succ" "Nat.rec" "Nat.add" "Nat.add_succ"
                    "Eq" "Eq.refl" "instHAdd" "rfl"])))
      (is (= 19 (count ds)))
      (is (= {:inductive-group 6 :def 12 :thm 1} (frequencies (map :kind ds))))
      (is (= :thm (:kind (last ds)))))
    (testing "Nat's inductive group"
      (let [g (first ds)
            nat (first (:types g))
            rec (first (:recs g))]
        (is (= :inductive-group (:kind g)))
        (is (= ["Nat"] (mapv (comp str :name) (:types g))))
        (is (= ["Nat.zero" "Nat.succ"] (mapv (comp str :name) (:ctors g))))
        (is (= [n/nat-zero n/nat-succ] (:ctors nat)))
        (is (= [0 0 true false] ((juxt :num-params :num-indices :rec? :reflexive?) nat)))
        (is (= n/nat-rec (:name rec)))
        (is (= 2 (count (:rules rec))))
        (is (= [[n/nat-zero 0] [n/nat-succ 1]] (mapv (juxt :ctor :nfields) (:rules rec))))
        (is (= [1 2 false] ((juxt :num-motives :num-minors :k?) rec)))
        (is (= [(n/from-string "u")] (:level-params rec)))
        (is (= [1 1] ((juxt :cidx :num-fields) (m "Nat.succ"))))
        (is (= n/nat (:induct (m "Nat.succ"))))))
    (testing "declaration fields"
      (let [add (m "Nat.add")]
        (is (= :safe (:safety add)))
        (is (pos-int? (:hints add)))
        (is (= [n/nat-add] (:all add)))
        (is (e/lam? (:value add))))
      (is (= :abbrev (:hints (m "HAdd.hAdd"))))
      (is (:k? (first (:recs (second ds))))))
    (testing "types print sensibly"
      (is (= "Nat" (str (:type (m "Nat.zero")))))
      (is (= "((n : Nat) -> Nat)" (str (:type (m "Nat.succ")))))
      (is (= "(Sort (succ 0))" (str (:type (m "Nat")))))
      (is (str/includes? (str (:type (m "Nat.add_succ"))) "Eq")))))

(deftest expression-ids-share-structure
  (let [ds (x/read-file fixture)
        m (by-name ds)
        nat-ty (:type (m "Nat.zero"))
        succ-ty (:type (m "Nat.succ"))]
    ;; expression 1 is the constant Nat, the type of Nat.zero and both the
    ;; binder type and body of Nat.succ's type
    (is (identical? nat-ty (e/binder-type succ-ty)))
    (is (identical? nat-ty (e/binder-body succ-ty)))
    (is (= (:type (m "Nat")) (e/sort (l/succ l/zero))))
    (is (not (identical? (:type (m "Nat")) (e/sort (l/succ l/zero)))) "a fresh Expr is equal, not the same object")
    (testing "a small export"
      (let [[d] (read-str (str "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
                               "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n"
                               "{\"ie\":0,\"sort\":0}\n"
                               "{\"ie\":1,\"forallE\":{\"binderInfo\":\"implicit\",\"body\":0,\"name\":1,\"type\":0}}\n"
                               "{\"ie\":2,\"app\":{\"fn\":1,\"arg\":1}}\n"
                               "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":2}}\n"))]
        (is (= :axiom (:kind d)))
        (is (identical? (e/app-fn (:type d)) (e/app-arg (:type d))))
        (is (= :implicit (e/binder-info (e/app-fn (:type d)))))))))

(def ^:private header "{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}\n")

(defn- rejection [s]
  (try (read-str s) nil (catch Exception ex (ex-data ex))))

(deftest bad-input-is-rejected
  (testing "unknown format version"
    (let [d (rejection "{\"meta\":{\"format\":{\"version\":\"9.9.9\"}}}\n")]
      (is (= :unsupported-export-format (:kind d)))
      (is (= "9.9.9" (:version d)))))
  (testing "no meta header"
    (is (= :malformed-export (:kind (rejection "{\"ie\":0,\"sort\":0}\n")))))
  (testing "malformed JSON"
    (let [d (rejection (str header "{\"ie\":0,\"sort\":\n"))]
      (is (= :malformed-export (:kind d)))
      (is (= 2 (:line d)))))
  (testing "a reference to an undefined id"
    (is (= {:kind :malformed-export :table "expression" :id 7 :line 2}
           (select-keys (rejection (str header "{\"ie\":0,\"app\":{\"fn\":7,\"arg\":7}}\n"))
                        [:kind :table :id :line]))))
  (testing "unknown record and variants"
    (is (= :malformed-export (:kind (rejection (str header "{\"frob\":1}\n")))))
    (is (= :malformed-export (:kind (rejection (str header "{\"ie\":0,\"weird\":1}\n")))))
    (is (= :malformed-export (:kind (rejection (str header "{\"ie\":0,\"natVal\":\"-3\"}\n")))))
    (is (= :malformed-export
           (:kind (rejection (str header "{\"ie\":0,\"sort\":0}\n"
                                  "{\"ie\":1,\"letE\":{\"name\":0,\"type\":0,\"value\":0,\"body\":0,\"nondep\":\"false\"}}\n")))))))

(deftest far-ids-are-stored-not-padded
  (testing "an id two billion past the end is read at once, and resolves"
    (let [t0 (System/currentTimeMillis)
          [d] (read-str (str header
                             "{\"in\":2000000000,\"str\":{\"pre\":0,\"str\":\"x\"}}\n"
                             "{\"ie\":2000000001,\"sort\":0}\n"
                             "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2000000000,\"type\":2000000001}}\n"))]
      (is (= "x" (str (:name d))))
      (is (e/sort? (:type d)))
      (is (< (- (System/currentTimeMillis) t0) 5000))))
  (testing "an id past the end that was never defined is still unknown"
    (is (= :malformed-export (:kind (rejection (str header "{\"in\":5000,\"str\":{\"pre\":0,\"str\":\"x\"}}\n"
                                                     "{\"ie\":0,\"const\":{\"name\":4999,\"us\":[]}}\n")))))))

(deftest a-lone-partial-definition-is-a-mutual-block
  (let [group #'x/group-mutual
        d (fn [s safety all] {:kind :def :name (n/from-string s) :safety safety :all (mapv n/from-string all)})]
    (is (= [:mutual-defs] (map :kind (group [(d "f" :partial ["f"])]))))
    (is (= [:def] (map :kind (group [(d "g" :unsafe ["g"])]))))
    (is (= [:def] (map :kind (group [(d "h" :safe ["h"])]))))))

(deftest literals-and-mdata
  (let [[d] (read-str (str header
                           "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"c\"}}\n"
                           "{\"ie\":0,\"natVal\":\"123456789012345678901234567890\"}\n"
                           "{\"ie\":1,\"strVal\":\"hi\"}\n"
                           "{\"ie\":2,\"mdata\":{\"data\":{\"z\":1,\"a\":\"s\",\"o\":{\"k\":[1]},\"b\":true},\"expr\":0}}\n"
                           "{\"ie\":3,\"sort\":0}\n"
                           "{\"def\":{\"all\":[1],\"hints\":\"opaque\",\"levelParams\":[],\"name\":1,"
                           "\"safety\":\"safe\",\"type\":3,\"value\":2}}\n"))
        v (:value d)]
    (is (= :def (:kind d)))
    (is (= :opaque (:hints d)))
    (is (e/mdata? v))
    (is (= [["z" "1"] ["a" "s"] ["o" "{\"k\":[1]}"] ["b" "true"]] (e/o0 v)))
    (is (= 123456789012345678901234567890N (e/lit-value (e/mdata-expr v))))))

(deftest ^:slow init-parses
  (let [t0 (System/currentTimeMillis)
        ds @init/decls
        ms (- (System/currentTimeMillis) t0)
        kinds (frequencies (map :kind ds))]
    (println "Init:" (count ds) "declarations in" ms "ms" kinds)
    (is (= {:thm 4190 :def 2289 :inductive-group 224 :opaque 14 :axiom 5 :quot 4} kinds))))
