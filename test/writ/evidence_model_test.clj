(ns writ.evidence-model-test
  "Unit and integration tests for `writ.evidence`: the unified per-law evidence
   set (#{:test :writ-proof :kernel}), `:require :kernel`, explicit law `:kind`
   (no ad-hoc flag inference), and the shared reason vocabulary (writ-x9d.9)."
  (:require [clojure.set :as set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.evidence :as evidence]
            [writ.spec :as spec]
            [writ.spec.kernel-cache :as kernel-cache]
            [writ.spec.plan :as plan]
            [writ.spec.prove :as spec-prove]
            [writ.spec.report :as report]
            [writ.spec.surface :as surface]))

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
                                  :kernel {:status :kernel-checked :theorems 1}}))))

  (testing "kernel-checked? normalizes legacy keyword :evidence values"
    (is (true? (evidence/kernel-checked? {:law 'l :evidence :kernel})))
    (is (false? (evidence/kernel-checked? {:law 'l :evidence :proof})))
    (is (false? (evidence/kernel-checked? {:law 'l :evidence :test})))
    (is (false? (evidence/kernel-checked? {:law 'l :evidence :writ-proof})))
    (is (true? (evidence/kernel-checked? {:law 'l :evidence :test
                                          :kernel {:status :kernel-checked :theorems 1}})))
    (is (true? (evidence/kernel-checked? {:law 'l :evidence #{:test :kernel}})))))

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

(deftest termination-laws-promoted-to-kernel-persist-and-enter-bundle-required
  (testing "require-evidence persists effective :kernel requirement for termination laws"
    (let [term {:law 'walk:decreases:1 :kind :termination :status :proved :trials 0
                :kernel {:status :kernel-checked :theorems 1}}
          laws [{:name 'walk:decreases:1 :kind :termination :opts {:require :proved}}]
          [out] (spec-prove/require-evidence [term] laws :kernel)]
      (is (= :kernel (:require out)))
      (is (= #{:writ-proof :kernel} (:evidence out)))
      (is (evidence/kernel-required? out :kernel))
      (is (evidence/kernel-required? (assoc term :require :proved :evidence #{:writ-proof :kernel}) :kernel))))

  (testing "end-to-end check includes promoted termination law in bundle :kernel :required and attestation record"
    (let [stub-check (fn [_ _ results _ _ _]
                       {:results (mapv #(assoc % :kernel {:status :kernel-checked :theorems 1}) results)
                        :evidence {:laws (mapv (fn [r] {:law (:law r) :theorems []}) results)
                                   :export {}}
                        :certificates []
                        :cache {:hits 0 :misses (count results)}})
          r (with-redefs [kernel-cache/check-laws stub-check]
              (spec/check 'writ.spec-demo.termination-square-spec
                          {:seed 42 :adequacy false :cache false :require :kernel}))
          dec-res (law-result r 'walk:decreases:1)
          rec-dec (first (filter #(= 'walk:decreases:1 (:law %)) (:laws (:writ.spec/record r))))
          required (set (get-in r [:writ.spec/proof-evidence :kernel :required]))]
      (is (:ok r) (:message r))
      (is (= :termination (:kind dec-res)))
      (is (= :kernel (:require dec-res)))
      (is (= :kernel (:require rec-dec)))
      (is (contains? required 'walk:decreases:1) (pr-str required))))

  (testing "end-to-end check with :require :kernel and :kernel false fails termination law with :require :kernel"
    (let [r (spec/check 'writ.spec-demo.termination-square-spec
                        {:seed 42 :adequacy false :cache false :require :kernel :kernel false})
          dec-res (law-result r 'walk:decreases:1)]
      (is (not (:ok r)))
      (is (= :unproved (:status dec-res)))
      (is (= :kernel (:require dec-res)))
      (is (= :not-attempted (:unproved-reason dec-res))))))

(deftest a-law-checked-under-an-assumption-is-not-kernel-evidence
  (let [assumes "an open record's other entries hold no infinite seq"
        r {:law 'a :kind :law :status :tested :trials 50
           :kernel {:status :kernel-checked :theorems 1 :assumes assumes}}
        [out] (spec-prove/require-evidence [r] [{:name 'a :kind :law}] :kernel)]
    (is (= #{:test} (evidence/evidence-of r)))
    (is (not (evidence/kernel-checked? r)))
    (is (= :not-checked (evidence/kernel-status r)))
    (is (= :unproved (:status out)))
    (is (= :assumed (:unproved-reason out)))
    (is (not (evidence/kernel-required? out :kernel)))
    (let [msg (report/format-report {:ok false :spec 'demo.spec :target 'demo.core :laws [out]
                                     :proof {:require :kernel :proved 0 :general 0 :tested 1 :laws 1}})]
      (is (str/includes? msg (str "checked only assuming " assumes)) msg))))

(deftest a-spec-built-on-one-that-requires-the-kernel-runs-it-there
  (let [ran (atom [])
        stub (fn [_ {:keys [spec-ns]} results _ _ _]
               (swap! ran conj spec-ns)
               {:results (mapv #(assoc % :kernel {:status :kernel-checked :theorems 1}) results)
                :evidence nil :cache {:status :off}})
        check (fn [opts]
                (reset! ran [])
                (with-redefs [kernel-cache/check-laws stub]
                  (spec/check 'writ.spec-demo.slug-user-spec
                              (merge {:seed 42 :adequacy false :coverage false :cache false} opts))))
        dep 'writ.spec-demo.slug-spec
        _ (require 'writ.spec-demo.slug-user-spec dep)
        before (get @surface/registry dep)]
    (testing "a dependency with no kernel requirement is asked for proof, and the kernel is not run on it"
      (is (:ok (check {:require :kernel})))
      (is (= '[writ.spec-demo.slug-user-spec] @ran)))
    (try
      (swap! surface/registry assoc-in [dep :require] :kernel)
      (testing "its own requirement is met by its own kernel run"
        (doseq [opts [{} {:require :kernel}]]
          (let [r (check opts)]
            (is (:ok r) (:message r))
            (is (some #{dep} @ran)))))
      (testing ":kernel false leaves it unmet, and what is built on it fails"
        (let [r (check {:kernel false})]
          (is (not (:ok r)))
          (is (= [] @ran))
          (is (str/includes? (:message r) "the kernel did not run") (:message r))))
      (finally (swap! surface/registry assoc dep before)))))

(deftest kernel-checked-law-is-not-reported-as-tested-not-proved
  (let [k-law {:law 'k-only :kind :law :status :tested :trials 50 :discarded 0
               :evidence #{:test :kernel}
               :kernel {:status :kernel-checked :theorems 1}}
        t-law {:law 'plain-tested :kind :law :status :tested :trials 50 :discarded 0
               :evidence #{:test}}
        base {:ok true :spec 'demo.spec :target 'demo.core
              :proof {:require :kernel :proved 0 :general 0 :tested 1 :laws 1}}]
    (testing "only a kernel-checked law -> no 'tested, not proved' diagnostic"
      (let [msg (report/format-report (assoc base :laws [k-law]))]
        (is (not (str/includes? msg "tested, not proved")) msg)
        (is (not (str/includes? msg "k-only")) msg)))
    (testing "mixed kernel-checked and tested-only laws -> only the unproved law is listed"
      (let [msg (report/format-report (assoc base
                                             :proof {:require :proved :proved 0 :general 0 :tested 2 :laws 2}
                                             :laws [k-law t-law]))]
        (is (str/includes? msg "; tested, not proved: plain-tested") msg)
        (is (not (str/includes? msg "k-only")) msg)))))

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
  (testing "every reason has its phrase"
    (doseq [k [:unsupported-type :unsupported-form :script-failed :no-proof
               :open-record :assumed :budget :timeout :out-of-scope :axioms :throws
               :vacuous :rejected :not-proved :not-attempted :commit-conflict :error]]
      (is (evidence/valid-reason? k) (str k))
      (is (string? (evidence/reason-text k)) (str k))))

  (testing "unproved prover outcomes carry a reason keyword from the shared vocabulary"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :adequacy false :require :proved})
          l (law-result r 'smallest-first)]
      (is (= :unproved (:status l)))
      (is (evidence/valid-reason? (:unproved-reason l)) (pr-str l)))))
