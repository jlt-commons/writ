(ns writ.bundle-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.proposition :as proposition]
            [writ.spec :as spec]))

(deftest canonical-identities-are-deterministic-and-injective
  (is (= (canonical/content-id {:a 1 :b #{2 3}})
         (canonical/content-id {:b #{3 2} :a 1})))
  (is (not= (canonical/content-id 1) (canonical/content-id "1")))
  (is (not= (canonical/content-id '(1 2)) (canonical/content-id [1 2])))
  (is (not= (canonical/content-id 1/2) (canonical/content-id 0.5)))
  (is (= (canonical/content-id "é漢字") (canonical/content-id "é漢字")))
  (is (not= (canonical/content-id "é") (canonical/content-id "e")))
  (is (= (canonical/content-id (cons 1 '(2))) (canonical/content-id '(1 2))))
  (is (= [55357 56832] (get-in (canonical/canonical "😀") [:root 2])))
  (when (= Float (class (float 1.0)))
    (is (not= (canonical/content-id (float 1.0)) (canonical/content-id (double 1.0)))))
  (is (not= (canonical/content-id 0.0) (canonical/content-id -0.0)))
  (let [shared [1 2]]
    (is (= (canonical/content-id [shared shared])
           (canonical/content-id [[1 2] [1 2]]))))
  (is (not= (canonical/content-id ##NaN) (canonical/content-id ##Inf))))

(defn- temp-path []
  (str ".target/bundle-test-" (System/nanoTime) ".edn"))

(defn- reidentify [value]
  (assoc value :id (canonical/content-id (dissoc value :id))))

(defn- exported []
  (let [path (temp-path)
        report (spec/check 'writ.spec-demo.index-spec
                           {:seed 1 :cache false :parallel false :bundle path})]
    (is (:ok report) (:message report))
    (is (.exists (io/file path)))
    (edn/read-string (slurp path))))

(deftest bundle-output-accepts-a-relative-path
  (let [path (str "bundle-test-" (System/nanoTime) ".edn")]
    (try
      (let [report (spec/check 'writ.spec-demo.index-spec
                               {:seed 1 :cache false :parallel false :bundle path})]
        (is (:ok report) (:message report))
        (is (:ok (bundle/verify path))))
      (finally (.delete (io/file path))))))

(deftest an-exported-proof-bundle-replays-independently
  (let [value (exported)
        result (bundle/verify value)]
    (is (= 4 (:writ.bundle/schema-version value)))
    (is (:ok result) (pr-str result))
    (is (seq (:laws result)))
    (is (every? #(= :replayed (:status %)) (:laws result)))
    (is (pos? (:contracts result)))))

(defn- checked-bundle [spec-ns]
  (let [path (str ".target/bundle-" spec-ns "-" (System/nanoTime) ".edn")]
    (spec/check spec-ns {:seed 42 :cache false :parallel false :bundle path})
    (edn/read-string (slurp path))))

(deftest a-proof-whose-terms-share-parts-replays-once-read-back
  ;; capture's (and (sequential? m) ...) names its test twice: one object as
  ;; the code is read, two equal ones in the file
  (testing "walk-spec"
    (let [value (checked-bundle 'writ.spec-demo.walk-spec)
          result (bundle/verify value)]
      (is (:ok result) (pr-str (dissoc result :detail)))
      (is (contains? (set (map :law (:laws result))) 'a-pair-binds-its-second))))
  (testing "fan-out-spec's 34650-order composed DAG replays once read back"
    (let [value (checked-bundle 'writ.spec-demo.fan-out-spec)
          result (bundle/verify value)]
      (is (:ok result) (pr-str (dissoc result :detail)))
      (is (contains? (set (map :law (:laws result))) 'fan-out#never)))))

(deftest a-tampered-law-trace-is-rejected-even-with-a-new-id
  (let [value (exported)
        tampered (reidentify
                  (update-in value [:laws 0 :trace]
                             (constantly {:by :not-a-proof})))
        result (bundle/verify tampered)]
    (is (not (:ok result)))
    (is (= :law-rejected (:error result)))))

(deftest a-tampered-contract-trace-is-rejected
  (let [value (exported)
        k (first (keys (get-in value [:contracts :traces])))
        tampered (reidentify
                  (assoc-in value [:contracts :traces k] {:by :not-a-proof}))
        result (bundle/verify tampered)]
    (is (not (:ok result)))
    (is (= :contracts-rejected (:error result)))))

(deftest unknown-cited-lemmas-and-bad-schemas-are-rejected
  (let [value (exported)]
    (testing "an unproved lemma cannot be injected into a law's context"
      (let [tampered (reidentify
                      (update-in value [:laws 0 :args :lemmas]
                                 #(conj (vec %) {:name 'forged/lemma
                                                 :prop '(forall [x Int] (= x x))})))
            result (bundle/verify tampered)]
        (is (not (:ok result)))
        (is (= :unknown-lemma (:error result)))))
    (testing "an unsupported schema is not accepted"
      (is (not (:ok (bundle/verify (assoc value :writ.bundle/schema-version 99))))))))

(deftest malformed-but-identified-bundles-are-rejected
  (is (= :invalid-bundle
         (:error (bundle/verify (reidentify {:writ.bundle/schema-version 4})))))
  (let [value (exported)
        duplicated (reidentify (update value :laws #(conj (vec %) (first %))))]
    (is (= :invalid-bundle (:error (bundle/verify duplicated))))))

(deftest composed-proof-bundles-replay-dependencies
  (let [path (str ".target/composed-bundle-" (System/nanoTime) ".edn")
        report (spec/check 'writ.spec-demo.shop-spec
                           {:seed 1 :cache false :parallel false :bundle path})
        value (edn/read-string (slurp path))
        result (bundle/verify value)]
    (is (:ok report) (:message report))
    (is (seq (:dependencies value)))
    (is (:ok result) (pr-str result))
    ;; the spec's two laws, the totality of checkout, and its call to auth/charge
    ;; keeping charge's :requires
    (is (= '[the-right-password-pays-the-total a-wrong-password-pays-nothing
             checkout:total checkout:keeps-requires]
           (mapv :law (:laws result))))))

(deftest alias-laws-are-checked-references
  ;; loop-lemma-spec's steps:loop-decreases:1 is proved as a lemma that
  ;; says the same
  (let [value (checked-bundle 'writ.spec-demo.loop-lemma-spec)
        i (first (keep-indexed (fn [i e] (when (= :alias (:kind e)) i)) (:laws value)))
        alias (get-in value [:laws i])
        prop (:prop alias)]
    (is (some? alias) (pr-str (mapv (juxt :law :kind) (:laws value))))
    (is (:ok (bundle/verify value)) (pr-str (bundle/verify value)))
    (testing "its bound variables renamed"
      (let [x (first (second prop))
            renamed (reidentify (assoc-in value [:laws i :prop] (proposition/subst-var prop x 'renamed)))]
        (is (= 'forall (first prop)) (pr-str prop))
        (is (:ok (bundle/verify renamed)) (pr-str (bundle/verify renamed)))))
    (testing "an alias of a law that is not there"
      (let [v (bundle/verify (reidentify (assoc-in value [:laws i :of] 'unknown/law)))]
        (is (= :alias-rejected (:error v)) (pr-str v))))
    (testing "an alias stating another law"
      (let [v (bundle/verify (reidentify (assoc-in value [:laws i :prop] '(forall [n Nat] (= n n)))))]
        (is (= :law-mismatch (:error v)) (pr-str v))))))

(deftest an-alias-under-a-name-the-spec-does-not-give-is-refused
  (doseq [spec-ns '[writ.spec-demo.slug-spec writ.spec-demo.member-spec]]
    (let [value (checked-bundle spec-ns)
          referenced (get-in value [:laws 0])
          alias {:law 'alias/extra :kind :alias :of (:law referenced)
                 :prop (get-in referenced [:args :prop])
                 :assumptions-used (:assumptions-used referenced)}
          v (bundle/verify (reidentify (update value :laws #(conj (vec %) alias))))]
      (is (:ok (bundle/verify value)) (str spec-ns))
      (is (= :law-mismatch (:error v)) (pr-str v))
      (is (= 'alias/extra (get-in v [:detail :law])) (pr-str v)))))

(deftest a-check-that-proves-little-makes-a-bundle-that-verifies
  ;; calc-spec proves one law (a number compiles to its push); the rest are only tested and
  ;; carry no proof in the bundle
  (let [value (checked-bundle 'writ.spec-demo.calc-spec)
        v (bundle/verify value)]
    (is (= '[a-number-is-pushed] (mapv :law (:laws value))))
    (is (:ok v) (pr-str v))
    (is (= :proved (get-in v [:statuses 'a-number-is-pushed])) (pr-str v))
    (is (every? #{:tested} (vals (dissoc (:statuses v) 'a-number-is-pushed))) (pr-str v))))

(deftest a-bundle-with-contracts-and-no-law-proved-replays-its-contracts
  ;; binders-spec proves its fns' contracts but none of its laws: the
  ;; contracts replay in the context the check would give a law
  (let [value (checked-bundle 'writ.spec-demo.binders-spec)
        v (bundle/verify value)]
    (is (empty? (:laws value)))
    (is (seq (get-in value [:contracts :traces])))
    (is (:ok v) (pr-str v))))

(deftest termination-laws-are-needed-where-a-fn-is-taken-at-its-totality
  (testing "nothing proved rests on an unproved termination law"
    (let [value (checked-bundle 'writ.spec-demo.termination-false-spec)
          v (bundle/verify value)]
      (is (not= :proved (get-in value [:statuses 'walk:decreases:1])))
      (is (:ok v) (pr-str v))))
  (testing "a law taking walk at its totality stands on walk's termination laws"
    (let [value (checked-bundle 'writ.spec-demo.termination-square-no-assumption-spec)
          v (bundle/verify value)]
      (is (some #(= 'walk:total (:law %)) (:laws value)))
      (is (= :law-mismatch (:error v)) (pr-str v))
      (is (= 'walk:decreases:1 (get-in v [:detail :law])) (pr-str v)))))

(deftest that-a-fn-ends-is-worked-out-again-by-a-replay
  ;; :ends says a recursive definition is shown to end, and at what types
  (let [value (exported)
        ends (into {} (filter (comp :ends val)) (get-in value [:context :defs]))]
    (is (seq ends))
    (doseq [[q _] ends, forged [nil '[Any Any Any Any]]
            :let [v (bundle/verify (reidentify (assoc-in value [:context :defs q :ends] forged)))]]
      (is (= [:law-mismatch [:defs]] [(:error v) (get-in v [:detail :keys])]) (str q forged)))))

(deftest a-law-a-test-refutes-carries-no-proof
  ;; frame-unknown-spec's award-adds throws on a test, though the prover
  ;; proves it: the bundle holds no proof of a law the check fails
  (let [value (checked-bundle 'writ.spec-demo.frame-unknown-spec)]
    (is (= :failed (get-in value [:statuses 'award-adds])))
    (is (not-any? #(= 'award-adds (:law %)) (:laws value)))
    (is (:ok (bundle/verify value)) (pr-str (bundle/verify value)))))

(deftest alpha-equivalence-respects-sequential-and-destructured-bindings
  (is (proposition/alpha= '(forall [x Nat] (let [x x] x))
                          '(forall [y Nat] (let [x y] x))))
  (is (= '(let [{:as x} m] x)
         (proposition/subst-var '(let [{:as x} m] x) 'x 'z))))
