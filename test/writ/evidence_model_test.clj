(ns writ.evidence-model-test
  "Unit and integration tests for `writ.evidence`: the unified per-law evidence
   set (#{:test :writ-proof :kernel}), `:require :kernel`, explicit law `:kind`
   (no ad-hoc flag inference), and the shared reason vocabulary (writ-x9d.9)."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.evidence :as evidence]
            [writ.lean.clj-model.reasons :as reasons]
            [writ.spec :as spec]
            [writ.spec.plan :as plan]
            [writ.spec.prove :as spec-prove]))

(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

;; ── Per-law evidence sets ───────────────────────────────────────────────────────────────

(deftest evidence-set-captures-every-combination
  (testing "failed, vacuous, and inconclusive laws hold #{}"
    (doseq [st [:failed :vacuous :inconclusive]]
      (is (= #{} (evidence/evidence-of {:law 'l :status st :trials 100})))))

  (testing "tested only -> #{:test}"
    (is (= #{:test} (evidence/evidence-of {:law 'l :status :tested :trials 100}))))

  (testing "closed evaluation / witness -> #{:writ-proof}"
    (is (= #{:writ-proof} (evidence/evidence-of {:law 'l :status :evaluated})))
    (is (= #{:writ-proof} (evidence/evidence-of {:law 'l :status :witnessed}))))

  (testing "termination law only evaluated -> #{:test}, never #{:writ-proof}"
    (is (= #{:test} (evidence/evidence-of {:law 'f:decreases:1 :kind :termination :status :evaluated}))))

  (testing "universal law tested and writ-proved -> #{:test :writ-proof}"
    (is (= #{:test :writ-proof} (evidence/evidence-of {:law 'l :status :proved :trials 100 :discarded 0}))))

  (testing "universal law proved with 0 trials -> #{:writ-proof}"
    (is (= #{:writ-proof} (evidence/evidence-of {:law 'l :status :proved :trials 0}))))

  (testing "tested and kernel-checked -> #{:test :kernel}"
    (is (= #{:test :kernel}
           (evidence/evidence-of {:law 'l :status :tested :trials 100
                                  :kernel {:status :kernel-checked :theorems 1}}))))

  (testing "tested, writ-proved, and kernel-checked -> #{:test :writ-proof :kernel}"
    (is (= #{:test :writ-proof :kernel}
           (evidence/evidence-of {:law 'l :status :proved :trials 100
                                  :kernel {:status :kernel-checked :theorems 1}})))))

;; ── Explicit law :kind (no ad-hoc flag inference) ───────────────────────────────────────

(deftest explicit-law-kind-replaces-flag-inference
  (testing "keeps-requires? requires explicit :kind :keeps-requires, never inferred from :guard-law"
    (is (evidence/keeps-requires? {:law 'f:keeps-requires :kind :keeps-requires}))
    (is (not (evidence/keeps-requires? {:law 'f:keeps-requires :guard-law true :total true})))
    (is (not (evidence/keeps-requires? {:law 'g:s:cases :kind :graph-guard :guard-law true}))))

  (testing "every law produced by check carries a valid explicit :kind"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42})]
      (is (:ok r) (:message r))
      (doseq [l (:laws r)]
        (is (contains? evidence/law-kinds (:kind l)) (pr-str l))
        (is (set? (:evidence l)) (pr-str l))
        (is (set/subset? (:evidence l) evidence/evidence-kinds) (pr-str l)))
      (is (= :law (:kind (law-result r 'sorted))))
      (is (= :totality (:kind (law-result r 'isort:total))))
      (is (= :graph-edge (:kind (law-result r 'sorting:unsorted:isort))))
      (is (= :graph-step (:kind (law-result r 'sorting:unsorted:isort->sorted))))))

  (testing "component :keeps-requires laws carry explicit :kind :keeps-requires"
    (let [r (spec/check 'writ.spec-demo.shop-spec {:seed 42 :adequacy false})]
      (is (:ok r) (:message r))
      (is (= :keeps-requires (:kind (law-result r 'checkout:keeps-requires)))))))

;; ── :require :kernel ────────────────────────────────────────────────────────────────────

(deftest require-kernel-fails-cleanly-when-not-kernel-checked
  (testing "check with :require :kernel and :kernel false fails cleanly with :not-attempted"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :adequacy false :require :kernel :kernel false})
          sorted (law-result r 'sorted)
          smallest (law-result r 'smallest-first)]
      (is (not (:ok r)))
      (is (= :kernel (:require (:proof r))))
      (is (= :unproved (:status sorted)))
      (is (= #{:test :writ-proof} (:evidence sorted)))
      (is (= :not-attempted (:unproved-reason sorted)))
      (is (= :unproved (:status smallest)))
      (is (= #{:test} (:evidence smallest)))
      (is (= :not-attempted (:unproved-reason smallest)))
      (is (str/includes? (:message r) "requires kernel evidence"))
      (is (str/includes? (:message r) "the kernel did not run"))))

  (testing "require-evidence satisfies :require :kernel iff :kernel is in :evidence"
    (let [checked {:law 'a :kind :law :status :proved :trials 50
                   :kernel {:status :kernel-checked :theorems 1}}
          tested-checked {:law 'b :kind :law :status :tested :trials 50
                          :kernel {:status :kernel-checked :theorems 1}}
          failed-budget {:law 'c :kind :law :status :proved :trials 50 :proof "by rewriting"
                         :kernel {:status :not-checked :reason :budget :detail "out of heartbeats"}}
          laws [{:name 'a :kind :law} {:name 'b :kind :law} {:name 'c :kind :law}]
          out (into {} (map (juxt :law identity))
                    (spec-prove/require-evidence [checked tested-checked failed-budget] laws :kernel))]
      (is (= :proved (:status (out 'a))))
      (is (= #{:test :writ-proof :kernel} (:evidence (out 'a))))
      (is (= :tested (:status (out 'b))))
      (is (= #{:test :kernel} (:evidence (out 'b))))
      (is (= :unproved (:status (out 'c))))
      (is (= #{:test :writ-proof} (:evidence (out 'c))))
      (is (= :budget (:unproved-reason (out 'c))))
      (is (evidence/kernel-required? (out 'a) :kernel))
      (is (evidence/kernel-required? (out 'b) :kernel))
      (is (not (evidence/kernel-required? (out 'c) :kernel))))))

(deftest attest-detects-kernel-requirement-and-evidence-weakenings
  (let [mk (fn [req ev]
             {:ok true :hashes {:spec "a" :target "b"} :questions [] :obligations []
              :laws [{:law 'p :kind :law :prop '(forall [x Nat] (= x x))
                      :status :proved :require req :evidence ev :assumptions-used []}]})]
    (testing "lowering :require :kernel to :proved or :total is :require-lowered"
      (let [w (spec/attest (mk :kernel #{:test :writ-proof :kernel})
                           (mk :proved #{:test :writ-proof :kernel}))]
        (is (not (:ok w)))
        (is (= [{:law 'p :what :require-lowered}] (:weakened w)))))
    (testing "dropping :kernel from :evidence is :evidence-dropped"
      (let [w (spec/attest (mk :proved #{:test :writ-proof :kernel})
                           (mk :proved #{:test :writ-proof}))]
        (is (not (:ok w)))
        (is (= [{:law 'p :what :evidence-dropped}] (:weakened w)))))
    (testing "adding :kernel evidence is not a weakening"
      (is (:ok (spec/attest (mk :proved #{:test :writ-proof})
                            (mk :proved #{:test :writ-proof :kernel})))))
    (testing "legacy keyword records (:proof / :test) remain comparable"
      (is (not (:ok (spec/attest (mk :proved :proof) (mk :proved #{:test})))))
      (is (:ok (spec/attest (mk :proved :proof) (mk :proved #{:test :writ-proof})))))))

(deftest plan-describes-require-kernel
  (let [ns-sym 'writ.evidence-model-test.kernel-plan-spec]
    (eval `(do
             (ns ~ns-sym (:require [writ.spec :refer [~'spec ~'ann ~'law]]))
             (~'spec ~'writ.spec-demo.kernel-laws {:test false :require :kernel})
             (~'ann ~'add [~'Int ~'Int ~'-> ~'Int])
             (~'law ~'add-comm (~'forall [~'a ~'Int ~'b ~'Int] (~'= (~'add ~'a ~'b) (~'add ~'b ~'a))))))
    (is (str/includes? (plan/plan ns-sym) "(every law must be kernel-checked)"))))

;; ── One shared reason vocabulary ────────────────────────────────────────────────────────

(deftest one-shared-reason-vocabulary
  (testing "writ.lean.clj-model.reasons aliases writ.evidence/reasons"
    (is (identical? evidence/reasons reasons/reasons))
    (doseq [k [:unsupported-type :unsupported-form :script-failed :no-proof
               :open-record :budget :timeout :out-of-scope :axioms :throws
               :vacuous :rejected :not-proved :not-attempted :commit-conflict :error]]
      (is (evidence/valid-reason? k) (str k))
      (is (string? (evidence/reason-text k)) (str k))))

  (testing "unproved prover outcomes carry a reason keyword from the shared vocabulary"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :adequacy false :require :proved})
          l (law-result r 'smallest-first)]
      (is (= :unproved (:status l)))
      (is (evidence/valid-reason? (:unproved-reason l)) (pr-str l)))))
