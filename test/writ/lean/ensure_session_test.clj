(ns writ.lean.ensure-session-test
  "laws/ensure-session! installs the model, the codecs and the lemma library as one build: when
  the library fails after the model went in, the session is left as it was, not with the
  model alone, which a later call would take for a ready session (writ-r4b)."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.ingest :as ingest]
            [writ.lean.test-env :as test-env]))

(use-fixtures :once core-support/isolated-session)

(defn- has? [n] (some? (env/lookup (a/env) (name/from-string n))))

(deftest a-failed-install-leaves-no-half-session
  (let [base @@#'laws/base-env
        model @@#'laws/model-env
        before (a/env)]
    (try
      ;; as on a process's first call: nothing installed yet
      (reset! @#'laws/base-env nil)
      (is (thrown-with-msg? Exception #"library broke"
                            (with-redefs [proof/install-library! (fn [] (throw (ex-info "library broke" {})))]
                              (laws/ensure-session!))))
      (is (not (has? "CljM.decSym")) "the model went in, but the install failed, so it is not kept")
      (let [unchanged? (identical? before (a/env))] (is unchanged?))
      (is (nil? @@#'laws/base-env))
      (finally
        (reset! @#'laws/base-env base)
        (reset! @#'laws/model-env model))))
  (is (= :ready (laws/ensure-session!)))
  (is (has? "CljM.decSym")))

(deftest ensure-session-ignores-unrelated-structure-registry-entries
  (let [saved-base @@#'laws/base-env
        saved-base-structs @@#'laws/base-structs
        saved-model @@#'laws/model-env
        saved-lemma @@#'laws/lemma-env
        saved-comp @@#'laws/composition-env
        saved-env @state/lean-env
        saved-structs @ingest/structure-registry
        bogus-key "EnsureSessionTest.UnrelatedStruct"]
    (try
      ;; Fresh base init when process already has unrelated structure-registry entries
      (a/init! @test-env/env)
      (reset! @#'laws/base-env nil)
      (reset! @#'laws/base-structs {})
      (reset! @#'laws/composition-env nil)
      (swap! ingest/structure-registry assoc bogus-key {:fields ['x]})
      (is (= :ready (laws/ensure-session!)))
      (is (has? "CljM.decSym"))
      (is (not (contains? @@#'laws/base-structs bogus-key))
          "build-session! initializes from a fresh structure registry")
      (is (not (contains? @ingest/structure-registry bogus-key))
          "ensure-session! publishes base-structs into ingest/structure-registry")
      (is (not (contains? @a/structure-registry bogus-key))
          "ensure-session! publishes base-structs into a/structure-registry")
      (is (= @@#'laws/base-structs @ingest/structure-registry))
      ;; Existing base-env reused when process env is not yet a model session
      (a/init! @test-env/env)
      (reset! ingest/structure-registry {bogus-key {:fields ['x]}})
      (is (= :ready (laws/ensure-session!)))
      (is (has? "CljM.decSym"))
      (is (not (contains? @ingest/structure-registry bogus-key)))
      (is (= @@#'laws/base-structs @ingest/structure-registry))
      (finally
        (reset! @#'laws/base-env saved-base)
        (reset! @#'laws/base-structs saved-base-structs)
        (reset! @#'laws/model-env saved-model)
        (reset! @#'laws/lemma-env saved-lemma)
        (reset! @#'laws/composition-env saved-comp)
        (reset! state/lean-env saved-env)
        (reset! ingest/structure-registry saved-structs)))))

(deftest ensure-session-and-atomically-publish-env-and-registry-together
  (let [saved-base @@#'laws/base-env
        saved-base-structs @@#'laws/base-structs
        saved-model @@#'laws/model-env
        saved-lemma @@#'laws/lemma-env
        saved-comp @@#'laws/composition-env
        saved-env @state/lean-env
        saved-structs @ingest/structure-registry
        stale-key "EnsureSessionRace.Stale"]
    (try
      (is (= :ready (laws/ensure-session!)))
      (let [base @@#'laws/base-env
            base-structs @@#'laws/base-structs]
        ;; 1. Deterministic interleaving at the exact point ensure-session! publishes state/lean-env:
        ;; a racing atomically build must not commit against base and then lose its structure-registry
        ;; entry to ensure-session!'s registry reset.
        (let [struct-key "EnsureSessionRace.Published"
              env-published (promise)
              build-done (promise)]
          (a/init! @test-env/env)
          (reset! ingest/structure-registry {stale-key {:fields ['stale]}})
          (add-watch state/lean-env ::ensure-race
                     (fn [_ _ _ new-val]
                       (when (identical? new-val base)
                         (deliver env-published true)
                         (deref build-done 100 nil))))
          (try
            (let [f-ensure (future (laws/ensure-session!))
                  f-build (future
                            (deref env-published 10000 nil)
                            (try
                              (a/atomically
                               (fn []
                                 (swap! state/lean-env env/update-extension ::race {} assoc struct-key true)
                                 (swap! ingest/structure-registry assoc struct-key {:fields ['x]})
                                 :built))
                              (finally
                                (deliver build-done true))))]
              (is (= :ready @f-ensure))
              (is (= :built @f-build))
              (is (realized? env-published))
              (is (has? "CljM.decSym"))
              (is (true? (get (env/get-extension @state/lean-env ::race {}) struct-key)))
              (is (= {:fields ['x]} (get @ingest/structure-registry struct-key))
                  "committed structure-registry entry must not be wiped by ensure-session!")
              (is (= {:fields ['x]} (get @a/structure-registry struct-key)))
              (is (not (contains? @ingest/structure-registry stale-key)))
              (is (every? (fn [[k v]] (= v (get @ingest/structure-registry k))) base-structs)))
            (finally
              (remove-watch state/lean-env ::ensure-race))))
        ;; 2. An atomically build already in flight when ensure-session! runs retries on the
        ;; newly published model session and keeps both its env and structure-registry updates.
        (let [struct-key "EnsureSessionRace.InFlight"
              in-flight (promise)
              ensure-done (promise)
              attempts (atom 0)]
          (a/init! @test-env/env)
          (reset! ingest/structure-registry {stale-key {:fields ['stale]}})
          (let [f-build (future
                          (a/atomically
                           (fn []
                             (when (= 1 (swap! attempts inc))
                               (deliver in-flight true)
                               (deref ensure-done 10000 nil))
                             (swap! state/lean-env env/update-extension ::race {} assoc struct-key true)
                             (swap! ingest/structure-registry assoc struct-key {:fields ['y]})
                             :built)))
                f-ensure (future
                           (deref in-flight 10000 nil)
                           (try
                             (laws/ensure-session!)
                             (finally
                               (deliver ensure-done true))))]
            (is (= :ready @f-ensure))
            (is (= :built @f-build))
            (is (>= @attempts 2))
            (is (has? "CljM.decSym"))
            (is (true? (get (env/get-extension @state/lean-env ::race {}) struct-key)))
            (is (= {:fields ['y]} (get @ingest/structure-registry struct-key)))
            (is (not (contains? @ingest/structure-registry stale-key)))))
        ;; 3. Repeated free-running concurrent trials: env commit and structure-registry entry
        ;; never diverge (never env-present with registry-missing).
        (dotimes [i 25]
          (let [struct-key (str "EnsureSessionRace.Trial" i)
                start (promise)]
            (a/init! @test-env/env)
            (reset! ingest/structure-registry {stale-key {:fields ['stale]}})
            (let [f-ensure (future (deref start 10000 nil) (laws/ensure-session!))
                  f-build (future
                            (deref start 10000 nil)
                            (a/atomically
                             (fn []
                               (swap! state/lean-env env/update-extension ::race {} assoc struct-key true)
                               (swap! ingest/structure-registry assoc struct-key {:fields ['z]})
                               :built)))]
              (deliver start true)
              (is (= :ready @f-ensure))
              (is (= :built @f-build))
              (is (has? "CljM.decSym"))
              (is (not (contains? @ingest/structure-registry stale-key)))
              (let [in-env? (true? (get (env/get-extension @state/lean-env ::race {}) struct-key))
                    in-reg? (= {:fields ['z]} (get @ingest/structure-registry struct-key))]
                (is (= in-env? in-reg?)
                    (str "trial " i ": env and structure-registry must stay consistent")))))))
      (finally
        (reset! @#'laws/base-env saved-base)
        (reset! @#'laws/base-structs saved-base-structs)
        (reset! @#'laws/model-env saved-model)
        (reset! @#'laws/lemma-env saved-lemma)
        (reset! @#'laws/composition-env saved-comp)
        (reset! state/lean-env saved-env)
        (reset! ingest/structure-registry saved-structs)))))
