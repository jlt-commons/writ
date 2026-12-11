(ns writ.bundle-generated-test
  "A bundle's generated laws must state what writ generates from the
  target's source and the spec the bundle carries: another law's proof
  filed under a generated name is refused."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.hash :as hash]
            [writ.spec :as spec]))

(defn- reidentify [value]
  (assoc value :id (canonical/content-id (dissoc value :id))))

(def ^:private evidence
  (memoize (fn [spec-ns]
             (let [r (spec/check spec-ns {:seed 42})]
               (:writ.spec/proof-evidence r)))))

(defn- entry [b law]
  (first (filter #(= law (:law %)) (:laws b))))

(defn- forge
  "b with law's entry replaced by other's, renamed law: other's proposition
  and proof under law's name."
  [b law other]
  (let [replacement (assoc (entry b other) :law law)]
    (reidentify (update b :laws (fn [ls] (mapv #(if (= law (:law %)) replacement %) ls))))))

(defn- drop-law [b law]
  (reidentify (update b :laws (fn [ls] (vec (remove #(= law (:law %)) ls))))))

(defn- refused-naming? [v law]
  (and (not (:ok v)) (str/includes? (pr-str v) (str law))))

(deftest a-decreases-law-must-state-what-the-source-gives
  (let [b (evidence 'writ.spec-demo.termination-square-spec)]
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
    (testing "another law's proof under f:decreases:1"
      (let [v (bundle/verify (forge b 'walk:decreases:1 'walk:total))]
        (is (refused-naming? v 'walk:decreases:1) (pr-str v))))
    (testing "f:decreases:1 left out"
      (let [v (bundle/verify (drop-law b 'walk:decreases:1))]
        (is (refused-naming? v 'walk:decreases:1) (pr-str v))))))

(deftest a-requires-companion-must-state-what-the-source-gives
  (let [b (evidence 'writ.spec-demo.termination-requires-spec)]
    (is (contains? (set (map :law (:laws b))) 'walk:requires:1))
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
    (let [v (bundle/verify (forge b 'walk:requires:1 'walk:decreases:1))]
      (is (refused-naming? v 'walk:requires:1) (pr-str v)))))

(deftest a-nat-companion-must-state-what-the-source-gives
  (let [b (evidence 'writ.spec-demo.termination-two-nat-spec)]
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
    (let [v (bundle/verify (forge b 'walk:nat:1:0 'walk:nat:1:1))]
      (is (refused-naming? v 'walk:nat:1:0) (pr-str v)))
    (let [v (bundle/verify (drop-law b 'walk:nat:1:1))]
      (is (refused-naming? v 'walk:nat:1:1) (pr-str v)))))

(deftest a-generated-name-the-source-does-not-give-is-refused
  (let [b (evidence 'writ.spec-demo.termination-square-spec)
        extra (assoc (entry b 'walk:total) :law 'walk:decreases:2)
        v (bundle/verify (reidentify (update b :laws conj extra)))]
    (is (refused-naming? v 'walk:decreases:2) (pr-str v))))

(deftest totality-and-ensures-laws-must-state-what-the-spec-gives
  (let [b (evidence 'writ.spec-demo.termination-square-spec)]
    (testing "another law's proof under f:total"
      (let [v (bundle/verify (forge b 'walk:total 'walk:ensures))]
        (is (refused-naming? v 'walk:total) (pr-str v))))
    (testing "another law's proof under f:ensures"
      (let [v (bundle/verify (forge b 'walk:ensures 'walk:total))]
        (is (refused-naming? v 'walk:ensures) (pr-str v))))
    (testing "a totality law of a fn the spec does not sign"
      (let [extra (assoc (entry b 'walk:total) :law 'other:total)
            v (bundle/verify (reidentify (update b :laws conj extra)))]
        (is (refused-naming? v 'other:total) (pr-str v))))))

(deftest a-law-takes-only-the-totality-its-lemmas-and-name-give
  (let [b (evidence 'writ.spec-demo.termination-square-spec)
        walk 'writ.spec-demo.termination-square/walk
        with-total-fns (fn [law m]
                         (reidentify (update b :laws (fn [ls] (mapv #(if (= law (:law %))
                                                                        (update % :args assoc :total true :total-fns m)
                                                                        %)
                                                                     ls)))))]
    (is (= {walk :self} (get-in (entry b 'walk:total) [:args :total-fns])))
    (testing "an ordinary law that takes its fn at its totality"
      (let [v (bundle/verify (with-total-fns 'walk:ensures {walk :self}))]
        (is (refused-naming? v 'walk:ensures) (pr-str v))))
    (testing "a law that takes a fn proved total with no lemma saying so"
      (let [v (bundle/verify (with-total-fns 'walk:ensures {walk :proved}))]
        (is (refused-naming? v 'walk:ensures) (pr-str v))))))

(deftest a-fresh-proof-cites-the-lemmas-its-checker-needs
  ;; the search tried square-nonneg for walk:decreases:1, but the checked
  ;; proof does without it: the bundle's assumptions are the replay's
  (let [r (spec/check 'writ.spec-demo.termination-requires-spec {:seed 42 :cache false})
        b (:writ.spec/proof-evidence r)]
    (is (:ok r) (:message r))
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))))

(deftest graph-laws-must-state-what-the-graph-gives
  (let [b (evidence 'writ.spec-demo.account-spec)]
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
    (testing "another law's proof under a graph step's name"
      (let [v (bundle/verify (forge b 'account:open:withdraw 'account:open:close))]
        (is (refused-naming? v 'account:open:withdraw) (pr-str v))))
    (testing "a graph law the graph does not give"
      (let [extra (assoc (entry b 'account:open:close) :law 'account:open:deposit)
            v (bundle/verify (reidentify (update b :laws conj extra)))]
        (is (refused-naming? v 'account:open:deposit) (pr-str v))))))

(deftest arity-laws-must-state-what-the-spec-gives
  (let [b (evidence 'writ.spec-demo.arities-ensures-spec)
        names (set (map :law (:laws b)))]
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
    (is (contains? names 'clamp%1:ensures) (pr-str names))
    (let [other (first (remove #{'clamp%1:ensures} (sort-by str names)))
          v (bundle/verify (forge b 'clamp%1:ensures other))]
      (is (refused-naming? v 'clamp%1:ensures) (pr-str v)))))

(deftest a-bundle-is-refused-once-its-sources-change
  (let [b (evidence 'writ.spec-demo.termination-square-spec)
        v (bundle/verify b)
        nss '[writ.spec-demo.termination-square writ.spec-demo.termination-square-proof
              writ.spec-demo.termination-square-spec]]
    (is (= nss (:sources v)) (pr-str v))
    (doseq [n nss]
      (testing (str "the source of " n " on the classpath is not the one hashed")
        (let [v (bundle/verify (reidentify (assoc-in b [:sources n] (hash/sha256 "an earlier text"))))]
          (is (= :source-changed (:error v)) (pr-str v))
          (is (= n (get-in v [:detail :ns])) (pr-str v)))))
    (testing "a source the check loads, left out"
      (let [v (bundle/verify (reidentify (update b :sources dissoc 'writ.spec-demo.termination-square-proof)))]
        (is (= :sources-mismatch (:error v)) (pr-str v))
        (is (= '[writ.spec-demo.termination-square-proof] (get-in v [:detail :missing])) (pr-str v))))
    (testing "a source the check does not load"
      (let [v (bundle/verify (reidentify (assoc-in b [:sources 'writ.spec-demo.account]
                                                    (get (bundle/loaded-sources '[writ.spec-demo.account])
                                                         'writ.spec-demo.account))))]
        (is (= :sources-mismatch (:error v)) (pr-str v))
        (is (= '[writ.spec-demo.account] (get-in v [:detail :extra])) (pr-str v))))
    (testing "a source not on the classpath"
      (let [v (bundle/verify (reidentify (assoc-in b [:sources 'writ.spec-demo.no-such-ns] (hash/sha256 "x"))))]
        (is (= :source-missing (:error v)) (pr-str v))))))

(deftest a-loop-law-must-carry-the-loop-the-source-has
  (let [b (evidence 'writ.spec-demo.loop-lemma-spec)
        law (:law (first (filter #(= :loop (:kind %)) (:laws b))))
        forged (reidentify (update b :laws (fn [ls] (mapv #(if (= law (:law %))
                                                             (assoc-in % [:loop :form] '(defn steps [n] 0))
                                                             %)
                                                          ls))))
        v (bundle/verify forged)]
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
    (is (refused-naming? v law) (pr-str v))
    (is (re-find #"not the loop the target's source has" (pr-str v)) (pr-str v))))

(deftest a-spec-with-a-regex-makes-a-bundle-that-verifies
  (let [b (evidence 'writ.spec-demo.bundle-regex-spec)]
    (is (some? b))
    (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))))
