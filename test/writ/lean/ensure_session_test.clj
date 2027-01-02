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
