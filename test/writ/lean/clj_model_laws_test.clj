(ns writ.lean.clj-model-laws-test
  "writ's laws taken to the kernel: a law as a goal about the Clojure model
  (writ.lean.clj-model.laws), proved by the model's script and checked by writ.kernel; the
  check's :kernel option; and the bundle's kernel evidence, checked again by
  writ.bundle.kernel and refused when tampered with."
  (:require [clojure.data.json :as json]
            [clojure.edn :as edn]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec-demo.kernel-laws]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-laws)
(defn- f [s] (symbol (str K) (str s)))

(defn- check [law prop & [tenv opts]]
  (kl/ensure-session!)
  (kl/check-law K law prop (or tenv {}) (or opts {})))

;; ── Types and forms ─────────────────────────────────────────────────────────────────────

(defn- refusal [prop & [tenv]]
  (try (kl/law-fn prop (or tenv {})) nil
       (catch clojure.lang.ExceptionInfo ex [(:writ.lean.clj-model.laws/reason (ex-data ex)) (ex-message ex)])))

(deftest a-law-becomes-one-fn-per-representation
  (testing "a list is a vector, a list, a lazy seq or nil, as writ draws it"
    (let [fs (kl/law-fn '(forall [xs (List Nat)] (= (count xs) (count xs))) {})]
      (is (= 4 (count fs)))
      (is (= [1 1 1 0] (map (comp count :codecs) fs)))))
  (testing "a record's optional field is absent, nil or a value"
    (is (= 3 (count (kl/law-fn '(forall [r {:a Nat :b (Opt Int)}] (= r r)) {})))))
  (testing "a tagged data type, one case per constructor; a refinement, its base and predicate"
    (is (= 2 (count (kl/law-fn '(forall [s Shape] (= s s))
                               {'Shape {:ctors {'circle {:fields ['Nat]} 'rect {:fields ['Nat 'Nat]}} :params []}}))))
    (let [[g] (kl/law-fn '(forall [x Small] (< x 9))
                         {:writ.spec/refines {'Small {:var 'x :base 'Int :pred '(< -5 x 5)}}})]
      (is (str/includes? (pr-str (:fn g)) "(< -5 x 5)"))))
  (testing "what the route does not take"
    (is (= :out-of-scope (first (refusal '(forall [x Nat] (exists [y Nat] (= x y)))))))
    (is (= :out-of-scope (first (refusal '(forall [x Nat] (throws? (inc x)))))))
    (is (= :out-of-scope (first (refusal '(forall [g (-> Nat Nat)] (= g g))))))
    (is (= :unsupported-type (first (refusal '(forall [x Any] (= x x))))))
    (is (= :unsupported-type (first (refusal '(forall [xs (List (Vec Nat))] (= xs xs))))))
    (is (= :unsupported-type (first (refusal '(forall [a (Opt (Opt (Opt Nat))), b (List Nat), c (List Int)] (= a a))))))
    (is (= :unsupported-type (first (refusal '(forall [t Tree] (= t t))
                                             {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Tree]}} :params []}}))))))

;; ── Checking a law ──────────────────────────────────────────────────────────────────────

(deftest small-laws-are-kernel-checked
  (doseq [[law prop tenv] [['commutes (list 'forall '[a Nat, b Nat] (list '= (list (f 'add) 'a 'b) (list (f 'add) 'b 'a)))]
                           ['in-range (list 'forall '[x Int, lo Int, hi Int]
                                            (list '=> '(<= lo hi) (list '<= 'lo (list (f 'clamp) 'x 'lo 'hi) 'hi)))]
                           ['count-kept (list 'forall '[xs (List Nat)] (list '= (list 'count (list (f 'double-all) 'xs)) '(count xs)))]
                           ['a-string (list 'forall '[r {:name String :n Nat}] (list 'string? (list (f 'label) 'r)))]
                           ['an-area (list 'forall '[s Shape] (list '<= 0 (list (f 'shape-area) 's)))
                            {'Shape {:ctors {'circle {:fields ['Nat]} 'rect {:fields ['Nat 'Nat]}} :params []}}]
                           ['keyword-kept '(forall [k Keyword, xs (Vec Int)] (and (keyword? k) (vector? xs)))]
                           ['small (list 'forall '[x Small] (list '< (list (f 'add) 'x 'x) 10))
                            {:writ.spec/refines {'Small {:var 'x :base 'Int :pred '(< -5 x 5)}}}]]]
    (let [r (check law prop tenv)]
      (is (= :checked (:kernel r)) (str law " " (:reason r) " " (:detail r)))
      (is (every? #{"propext" "Quot.sound" "Classical.choice"} (:axioms r)) (str law)))))

(deftest a-law-that-does-not-hold-is-not-checked
  (let [r (check 'wrong (list 'forall '[a Nat] (list '= (list (f 'add) 'a 1) 'a)))]
    (is (= :not-checked (:kernel r)))
    (is (= :script-failed (:reason r)))))

(deftest a-law-past-its-budget-is-not-checked
  (let [r (check 'slow (list 'forall '[xs (List Nat)] (list '= (list 'count (list (f 'double-all) 'xs)) '(count xs)))
                 {} {:budget-ms 1})]
    (is (= [:not-checked :budget] [(:kernel r) (:reason r)]))))

(deftest a-fn-with-no-source-is-refused-not-assumed
  (let [r (check 'opaque '(forall [x Nat] (= (writ.spec/same x) x)))]
    (is (= :not-checked (:kernel r)))
    (is (= :unsupported-form (:reason r)))))

;; ── The check's :kernel option and the bundle ───────────────────────────────────────────

(def ^:private bundle-path
  (str (System/getProperty "java.io.tmpdir") "/writ-kernel-laws-" (System/nanoTime) ".bundle"))

(def ^:private report
  (delay (spec/check 'writ.spec-demo.kernel-laws-spec {:kernel true :bundle bundle-path})))

(deftest a-check-reports-each-law-the-kernel-checked
  (let [by (into {} (map (juxt :law :kernel)) (:laws @report))]
    (is (= :kernel-checked (:status (by 'add-commutes))))
    (is (= :kernel-checked (:status (by 'clamp-stays-in-range))))
    (is (= :kernel-checked (:status (by 'double-all-keeps-the-count))))
    (is (= [:not-checked :script-failed] ((juxt :status :reason) (by 'total-is-not-negative))))
    (is (= [:not-checked :not-proved] ((juxt :status :reason) (by 'a-label-is-a-string)))
        "only a proved law is attempted"))
  (is (= {:checked 3 :laws 6 :not-checked {:not-proved 2 :script-failed 1}} (:kernel @report)))
  (is (str/includes? (:message @report) "3 of 6 laws checked by writ's kernel"))
  (testing "the statuses and :require are as they are without :kernel"
    (let [plain (spec/check 'writ.spec-demo.kernel-laws-spec {})]
      (is (= (map (juxt :law :status) (:laws plain)) (map (juxt :law :status) (:laws @report))))
      (is (not-any? :kernel (:laws plain)))
      (is (not (contains? plain :kernel))))))

(defn- reid [b] (assoc b :id (canonical/content-id (dissoc b :id))))

(defn- tamper-theorem
  "bundle b with the last theorem record of its export changed by g."
  [b g]
  (let [lines (vec (str/split-lines (get-in b [:kernel :export])))
        i (last (keep-indexed (fn [i l] (when (str/starts-with? l "{\"thm\"") i)) lines))]
    (reid (assoc-in b [:kernel :export]
                    (str/join "\n" (update lines i #(json/write-str (g (json/read-str %)))))))))

(deftest the-bundle-carries-the-checked-theorems
  @report
  (let [b (edn/read-string (slurp bundle-path))
        r (bundle/verify b)]
    (is (:ok r) (pr-str (select-keys r [:error :detail])))
    (is (= #{'add-commutes 'clamp-stays-in-range 'double-all-keeps-the-count} (set (:kernel-checked r))))
    (testing "a tampered bundle is refused"
      (let [thms (keep (fn [l] (when (str/starts-with? l "{\"thm\"") (json/read-str l)))
                       (str/split-lines (get-in b [:kernel :export])))
            other (first thms)]
        (is (= :invalid-bundle (:error (bundle/verify (update-in b [:kernel :laws] pop))))
            "its id no longer matches")
        (is (= :kernel-rejected (:error (bundle/verify (tamper-theorem b #(assoc-in % ["thm" "type"] (get-in other ["thm" "type"]))))))
            "a statement altered")
        (is (= :kernel-rejected (:error (bundle/verify (tamper-theorem b #(assoc-in % ["thm" "value"] (get-in other ["thm" "value"]))))))
            "a proof altered")
        (is (= :kernel-statement-rejected
               (:error (bundle/verify (reid (update-in b [:kernel :laws 0 :theorems 0 :codecs] #(mapv (constantly "CljM.encBool") %)))))))
        (is (= :kernel-unknown-law
               (:error (bundle/verify (reid (assoc-in b [:kernel :laws 0 :law] 'no-such-law))))))
        (is (= :kernel-unsafe-declaration
               (:error (bundle/verify (reid (update-in b [:kernel :export] str
                                                       "\n{\"axiom\":{\"name\":0,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"))))))))))
