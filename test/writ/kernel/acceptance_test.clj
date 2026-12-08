(ns writ.kernel.acceptance-test
  "The kernel against Lean's own exports: every declaration of a Lean
  export is admitted in order from an empty environment, and a corrupted
  one is refused.  The preludes are from Ansatz (Apache 2.0); Lean's Init
  subset, init-medium, is checked too when an Ansatz checkout is beside
  this one."
  (:require [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]))

(defn- admit-all
  "env with every item of decls admitted in order; the first refusal throws."
  [decls]
  (reduce ind/add-item env/empty-env decls))

(defn- refused? [decls]
  (try (admit-all decls) false
       (catch clojure.lang.ExceptionInfo ex (some? (:kernel/error (ex-data ex))))))

(deftest leans-preludes-are-admitted
  (doseq [f ["lex-prelude" "sizeof-prelude"]]
    (testing f
      (let [decls (export/read-file (str "test/writ/kernel/fixtures/" f ".ndjson.gz"))
            ev (admit-all decls)]
        (is (= (count (mapcat #(if (= :inductive-group (:kind %)) (:types %) [%]) decls))
               (count (filter #(contains? (:constants ev) (:name %))
                              (mapcat #(if (= :inductive-group (:kind %)) (:types %) [%]) decls)))))))))

(defn- swap-first [decls pred f]
  (let [i (first (keep-indexed (fn [i d] (when (pred d) i)) decls))]
    (assoc (vec decls) i (f (nth decls i)))))

(deftest a-corrupted-export-is-refused
  (let [decls (export/read-file "test/writ/kernel/fixtures/lex-prelude.ndjson.gz")
        thms (filter #(= :thm (:kind %)) decls)
        [a b] (filter #(not= (:type %) (:type (first thms))) thms)]
    (testing "a theorem proved by another theorem's proof"
      (is (refused? (swap-first decls #(= (:name a) (:name %)) #(assoc % :value (:value b))))))
    (testing "a theorem stating something else than its proof proves"
      (is (refused? (swap-first decls #(= (:name a) (:name %)) #(assoc % :type (:type b))))))
    (testing "a definition whose value is replaced by a Prop"
      (is (refused? (swap-first decls #(and (= :def (:kind %)) (not (e/sort? (:type %))))
                                #(assoc % :value e/prop)))))
    (testing "a declaration out of order: used before it is declared"
      (is (refused? (rest decls))))))

(def ^:private init-medium "../../../../ansatz/resources/ansatz/init-medium.ndjson.gz")

(deftest ^:slow leans-init-is-admitted
  (let [paths [(System/getenv "WRIT_LEAN_INIT") init-medium
               "/Users/yogthos/src/ansatz/resources/ansatz/init-medium.ndjson.gz"]
        path (first (filter #(and % (.exists (io/file %))) paths))]
    (if-not path
      (println "skipping init-medium: set WRIT_LEAN_INIT to an Ansatz init-medium.ndjson.gz")
      (let [t (System/currentTimeMillis)
            decls (export/read-file path)
            ev (admit-all decls)]
        (println "init-medium:" (count decls) "items admitted in" (- (System/currentTimeMillis) t) "ms")
        (is (= 6726 (count decls)))
        (is (contains? (:constants ev) (writ.kernel.name/from-string "Nat.add_succ")))))))
