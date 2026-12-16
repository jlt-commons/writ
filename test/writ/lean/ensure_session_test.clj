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
            [writ.lean.name :as name]))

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
