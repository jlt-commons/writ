(ns writ.kernel.replay-test
  "Ported from Ansatz's test/ansatz/export/non_safe_replay_test.clj,
  test/ansatz/export/parser_test.clj and test/ansatz/constructions_test.clj
  (Apache 2.0): real Lean exports replayed through the reader and the
  kernel.  Mutual unsafe and partial blocks (a Lean 4.33.1 capture),
  quotient records interleaved with other declarations (Lean 4.29), and
  the inductive constructions of Ansatz's T10 reference file: reflexive,
  nested, mutual and indexed families, with a program over Spin computed
  by its recursor.  None of these needs Init."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]))

(defn- nm [s] (n/from-string s))
(defn- c ([s] (e/const (nm s) [])) ([s lvls] (e/const (nm s) lvls)))
(defn- pi [x d body] (e/pi x d body :default))
(defn- lam [x d body] (e/lam x d body :default))
(defn- ap [f & xs] (e/mk-apps f xs))
(def ^:private b e/bvar)
(defn- lit [k] (e/nat-lit k))
(def ^:private l1 (l/succ l/zero))
(def ^:private nat (c "Nat"))

(defn- refusal [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo ex (or (:kernel/error (ex-data ex)) :error))))

(defn- fixture [f] (vec (export/read-file (str "test/writ/kernel/fixtures/" f))))
(defn- admit [ds] (reduce ind/add-item env/empty-env ds))

(defn- defn* [s type value & {:as more}]
  (merge {:kind :def :name (nm s) :level-params [] :type type :value value :hints 1 :safety :safe :all [(nm s)]} more))
(defn- thm [s type value] {:kind :thm :name (nm s) :level-params [] :type type :value value :all [(nm s)]})

(defn- read-lines [& lines]
  (vec (export/read-declarations (java.io.StringReader. (apply str (map #(str % "\n") lines))))))

;; --- the reader ---------------------------------------------------------------------------

(deftest the-format-version-is-checked
  (is (= 1 (count (read-lines "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"
                              "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}"
                              "{\"ie\":0,\"sort\":0}"
                              "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}"))))
  (doseq [v ["\"3.1.1\"" "\"2.0.0\"" "null"]]
    (is (thrown? Exception (read-lines (str "{\"meta\":{\"format\":{\"version\":" v "}}}"))) v)))

(deftest mutual-non-safe-blocks-are-one-item
  (let [ds (fixture "non-safe-native-4.33.ndjson")]
    (is (= [:axiom :mutual-defs :mutual-defs] (mapv :kind ds)))
    (is (= [[:unsafe :unsafe] [:partial :partial]] (mapv #(mapv :safety (:decls %)) (rest ds))))))

;; --- mutual unsafe and partial blocks -----------------------------------------------------

(deftest a-native-non-safe-capture-replays
  (let [env (admit (fixture "non-safe-native-4.33.ndjson"))
        P (c "NativeNonSafeSCC.P")]
    (doseq [s ["unsafeLeft" "unsafeRight" "partialLeft" "partialRight"]]
      (is (some? (env/lookup env (nm (str "NativeNonSafeSCC." s)))) s))
    (testing "no safe proof through either block"
      (is (= :unsafe-reference (refusal #(tc/add-decl env (thm "bad" P (c "NativeNonSafeSCC.unsafeLeft"))))))
      (is (= :partial-reference (refusal #(tc/add-decl env (thm "bad" P (c "NativeNonSafeSCC.partialLeft")))))))
    (testing "the block's members are refused when added one by one as safe definitions"
      (let [[ax unsafe-block] (fixture "non-safe-native-4.33.ndjson")
            env (admit [ax])]
        (is (some? (refusal #(tc/add-decl env (assoc (first (:decls unsafe-block)) :safety :safe)))))))))

;; --- quotients ----------------------------------------------------------------------------

(deftest a-quotient-capture-replays
  (let [[eq & quots :as ds] (fixture "quotient-4.29.ndjson")]
    (is (= [:inductive-group :quot :quot :quot :quot] (mapv :kind ds)))
    (is (env/quot-enabled? (admit ds)))
    (testing "unrelated declarations between the quotient records"
      (let [P {:kind :axiom :name (nm "A") :level-params [] :type e/prop}
            loop* (defn* "loop" e/prop (c "loop") :safety :unsafe)
            env (admit (concat [eq P (first quots) loop*] (rest quots)))]
        (is (env/quot-enabled? env))))
    (is (= :already-declared (refusal #(admit (concat ds [(first quots)])))))
    (is (not (env/quot-enabled? (admit (butlast ds)))) "three of the four records")))

;; --- constructions ------------------------------------------------------------------------

(def ^:private constructions (delay (admit (fixture "constructions.ndjson.gz"))))
(defn- t10 [s] (str "T10Reference." s))
(def ^:private spin (c (t10 "Spin")))
(defn- sp [s & args] (apply ap (c (t10 (str "Spin." s))) args))

(def ^:private spin-run
  "pure v => v, await id k => run (k id), yield v k => v + run k"
  (ap (c (t10 "Spin.rec") [l1]) (lam "t" spin nat) (lam "v" nat (b 0))
      (lam "id" nat (lam "k" (pi "v" nat spin) (lam "ih" (pi "v" nat nat) (ap (b 0) (b 2)))))
      (lam "v" nat (lam "k" spin (lam "ih" nat (ap (c "Nat.add") (b 2) (b 0)))))))

(deftest the-constructions-export-is-admitted
  (let [env @constructions, lookup #(env/lookup env (nm (t10 %)))]
    (is (:reflexive? (lookup "Spin")) "await's continuation takes a Nat")
    (is (:reflexive? (lookup "Inf")))
    (is (= 1 (:num-nested (lookup "Rose"))) "Rose nests in List")
    (is (= [(nm (t10 "Tree")) (nm (t10 "Forest"))] (:all (lookup "Tree"))))
    (is (= 1 (:num-indices (lookup "Vec"))))
    (is (= [] (:level-params (lookup "Disj.rec"))) "a Prop with two constructors eliminates only into Prop")))

(deftest a-program-over-spin-computes
  (let [env (tc/add-decl @constructions (defn* "spinRun" (pi "t" spin nat) spin-run))
        prog (sp "yield" (lit 2) (sp "await" (lit 3) (lam "v" nat (sp "pure" (ap (c "Nat.succ") (b 0))))))
        claim (fn [k] (ap (c "Eq" [l1]) nat (ap (c "spinRun") prog) (lit k)))
        refl (ap (c "Eq.refl" [l1]) nat (lit 6))]
    (is (= (lit 6) (tc/whnf (tc/mk-tc env) (ap (c "spinRun") prog))))
    (is (nil? (refusal #(tc/add-decl env (thm "spinRun6" (claim 6) refl)))) "by rfl")
    (is (= :value-type-mismatch (refusal #(tc/add-decl env (thm "spinRun5" (claim 5) refl)))))))

(deftest a-sort-reached-through-abbreviations
  ;; PropAlias3 := PropAlias2 := ... := Prop; an inductive whose header is PropAlias3 is a Prop
  (let [env (reduce (fn [env i] (tc/add-decl env (defn* (str "PropAlias" i) (e/sort l1)
                                                        (if (zero? i) e/prop (c (str "PropAlias" (dec i)))) :hints :abbrev)))
                    @constructions (range 4))
        eq00 (ap (c "Eq" [l1]) nat (lit 0) (lit 0))
        add (fn [s field] (ind/add-declaration env {:lparams [] :nparams 0 :unsafe? false
                                                    :types [{:name (nm s) :type (c "PropAlias3")
                                                             :ctors [{:name (nm (str s ".mk")) :type (pi "h" field (c s))}]}]}))
        both (add "AliasBoth" eq00)
        bad (add "AliasBad" nat)]
    (is (tc/prop? (tc/mk-tc both) (c "AliasBoth")))
    (is (= [(nm "u")] (:level-params (env/lookup both (nm "AliasBoth.rec")))) "only proof fields: large elimination")
    (is (nil? (refusal #(tc/check (tc/mk-tc both) (lam "p" (c "AliasBoth") (e/proj (nm "AliasBoth") 0 (b 0)))))))
    (is (= [] (:level-params (env/lookup bad (nm "AliasBad.rec")))) "a data field: Prop only")
    (is (= :invalid-proj (refusal #(tc/check (tc/mk-tc bad) (lam "p" (c "AliasBad") (e/proj (nm "AliasBad") 0 (b 0)))))))))
