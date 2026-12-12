(ns writ.bundle-trust-test
  "What verify re-establishes beyond the proofs: each assumption the
  bundle says held is checked again as the check checks it (a signature
  resolves outside the target; a law stays off the target and passes its
  trials again, with the seed the check drew) and reported as trusted, not
  proved; and each nested spec whose interface a law rests on comes with
  its own bundle, verified with it, whose check passed."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.spec :as spec]))

(defn- reidentify [value]
  (assoc value :id (canonical/content-id (dissoc value :id))))

(def ^:private evidence
  (memoize (fn [spec-ns]
             (:writ.spec/proof-evidence (spec/check spec-ns {:seed 42})))))

(def ^:private statements
  (memoize (fn [b]
             ((requiring-resolve 'writ.spec.check/law-statements)
              (:spec b) {:target (:target b) :proof (:proof b)}))))

(defn- refused-naming? [v x]
  (and (not (:ok v)) (str/includes? (pr-str (:detail v)) (str x))))

(defn- with-assumed-lemma
  "b with assumption law name among those it says held, stated as the
  spec states it, with trials as the check would run them."
  [b name]
  (let [prop (get (:assumptions (statements b)) name)]
    (is (some? prop) (str name " is not an assumption of " (:spec b)))
    (reidentify (-> b
                    (update-in [:assumptions :lemmas] conj {:name name :prop prop})
                    (assoc-in [:assumption-trials :seeds name] 42)))))

(deftest an-assumption-the-check-found-failing-is-refused
  (testing "an assumption law its trials refute"
    (let [b (evidence 'writ.spec-demo.slug-false-spec)]
      (is (:ok (bundle/verify b)) (pr-str (bundle/verify b)))
      (is (not-any? #(= 'trim-empties (:name %)) (get-in b [:assumptions :lemmas])))
      (let [v (bundle/verify (with-assumed-lemma b 'trim-empties))]
        (is (= :assumption-failed (:error v)) (pr-str v))
        (is (refused-naming? v 'trim-empties)))
      (testing ", its trials cut down to one small one"
        (let [v (bundle/verify (reidentify (assoc (with-assumed-lemma b 'trim-empties)
                                                  :assumption-trials {:trials 1 :max-size 1
                                                                      :seeds {'trim-empties 42}})))]
          (is (= :assumption-failed (:error v)) (pr-str v))))))
  (testing "an assumption law about the target"
    (let [b (evidence 'writ.spec-demo.slug-cheat-spec)
          v (bundle/verify (with-assumed-lemma b 'clean-is-idempotent))]
      (is (= :assumption-failed (:error v)) (pr-str v))
      (is (refused-naming? v 'clean-is-idempotent))))
  (testing "an assumption law reaching the target through a helper"
    (let [b (evidence 'writ.spec-demo.slug-indirect-spec)
          v (bundle/verify (with-assumed-lemma b 'cl-is-idempotent))]
      (is (= :assumption-failed (:error v)) (pr-str v))
      (is (refused-naming? v 'cl-is-idempotent))))
  (testing "an assumed signature of a fn that does not exist"
    (let [b (evidence 'writ.spec-demo.hypot-missing-spec)
          [q sig] (first (remove #(contains? (get-in b [:assumptions :sigs]) (key %))
                                 (:assumes (statements b))))
          v (bundle/verify (reidentify (assoc-in b [:assumptions :sigs q] sig)))]
      (is (some? q))
      (is (not (contains? (get-in b [:assumptions :sigs]) q)))
      (is (= :assumption-failed (:error v)) (pr-str v))
      (is (refused-naming? v q)))))

(deftest an-assumption-law-carries-the-seed-of-its-trials
  (let [b (evidence 'writ.spec-demo.slug-spec)
        names (map :name (get-in b [:assumptions :lemmas]))]
    (is (= (set names) (set (keys (get-in b [:assumption-trials :seeds])))) (pr-str (:assumption-trials b)))
    (testing "one with no seed is not a bundle"
      (let [v (bundle/verify (reidentify (update-in b [:assumption-trials :seeds] dissoc (first names))))]
        (is (= :invalid-bundle (:error v)) (pr-str v))))))

(deftest assumptions-are-reported-as-trusted
  (let [b (evidence 'writ.spec-demo.slug-spec)
        v (bundle/verify b)
        trusted (into {} (map (juxt #(or (:assumption %) (:fn %)) identity)) (:trusted v))]
    (is (:ok v) (pr-str (select-keys v [:error :detail])))
    (testing "every assumption, law and signature"
      (is (= (into (set (keys (get-in b [:assumptions :sigs])))
                   (map :name (get-in b [:assumptions :lemmas])))
             (set (keys trusted)))
          (pr-str (:trusted v))))
    (testing "a law's evidence is its trials, run again; a signature's that it resolves"
      (is (= :tested (get-in trusted ['trim-drops-padding :evidence])))
      (is (= :resolved (get-in trusted ['clojure.string/trim :evidence]))))
    (testing "with the laws that rest on it"
      (is (= '[padded-strings-share-a-slug padding-is-ignored]
             (get-in trusted ['trim-drops-padding :laws]))
          (pr-str (get trusted 'trim-drops-padding))))))

(deftest a-nested-spec-comes-with-its-bundle
  (let [b (evidence 'writ.spec-demo.front-desk-spec)
        nested (first (:nested b))
        v (bundle/verify b)]
    (is (= ['writ.spec-demo.onboarding-spec] (mapv :spec (:nested b))))
    (is (:ok v) (pr-str (select-keys v [:error :detail])))
    (is (= '[{:spec writ.spec-demo.onboarding-spec
              :laws [front-desk:writ.spec-demo.onboarding:done:ensures
                     front-desk:writ.spec-demo.onboarding:error:ensures]}]
           (mapv #(select-keys % [:spec :laws]) (:nested v)))
        (pr-str (:nested v)))
    (testing "left out"
      (let [v (bundle/verify (reidentify (assoc b :nested [])))]
        (is (= :nested-mismatch (:error v)) (pr-str v))
        (is (refused-naming? v 'writ.spec-demo.onboarding-spec))))
    (testing "another spec's bundle in its place"
      (let [v (bundle/verify (reidentify (assoc b :nested [(evidence 'writ.spec-demo.index-spec)])))]
        (is (= :nested-mismatch (:error v)) (pr-str v))))
    (testing "forged: a nested law's status dropped"
      (let [law (first (keys (:statuses nested)))
            forged (reidentify (update nested :statuses dissoc law))
            v (bundle/verify (reidentify (assoc b :nested [forged])))]
        (is (= :nested-rejected (:error v)) (pr-str v))
        (is (refused-naming? v 'writ.spec-demo.onboarding-spec))
        (is (refused-naming? v law))))
    (testing "forged: its id stale"
      (let [v (bundle/verify (reidentify (assoc-in b [:nested 0 :statuses] {})))]
        (is (= :nested-rejected (:error v)) (pr-str v))))
    (testing "its check failed"
      ;; a law it did not prove: one it proved said to fail is a forgery (rejected, above)
      (let [law 'onboarding:fetch-profile:found
            failed (reidentify (assoc-in nested [:statuses law] :failed))
            v (bundle/verify (reidentify (assoc b :nested [failed])))]
        (is (= :nested-failed (:error v)) (pr-str v))
        (is (refused-naming? v law))))))

(deftest a-bundle-with-no-nested-spec-names-none
  (let [b (evidence 'writ.spec-demo.slug-spec)
        v (bundle/verify (reidentify (assoc b :nested [(evidence 'writ.spec-demo.onboarding-spec)])))]
    (is (= [] (:nested b)))
    (is (= :nested-mismatch (:error v)) (pr-str v))))

(deftest a-dependency-whose-check-failed-is-refused
  (let [b (evidence 'writ.spec-demo.shop-spec)
        dep (first (:dependencies b))
        law 'a-charge-is-the-amount
        ;; the check found it failing: no proof of it, and its status says so
        failed (reidentify (-> dep
                               (assoc-in [:statuses law] :failed)
                               (update :laws (fn [ls] (vec (remove #(= law (:law %)) ls))))))
        v (bundle/verify (reidentify (assoc b :dependencies [failed])))]
    (is (:ok (bundle/verify b)))
    (is (= :dependency-failed (:error v)) (pr-str v))
    (is (refused-naming? v law))))
