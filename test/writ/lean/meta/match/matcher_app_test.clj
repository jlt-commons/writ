(ns writ.lean.meta.match.matcher-app-test
  "MatcherApp.addArg: a matcher application transports an extra argument and refines its type.
  Ansatz defines the probe with a/defn; here the probe's matcher comes from the match compiler
  directly and the probe's value is written as the elaborator would produce it.

  Ported from Ansatz's test/ansatz/meta/match/matcher_app_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is]]
            [writ.lean.test-env :as test-env]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]
            [writ.lean.tc :as tc]
            [writ.lean.meta.constructions.util :as u]
            [writ.lean.meta.match.basic :as b]
            [writ.lean.meta.match.match :as m]
            [writ.lean.meta.match.matcher-info :as mi]
            [writ.lean.meta.match.matcher-app :as matcher-app]
            [writ.lean.meta.tactic.cases :as c]))

(defn- probe-env
  "Init with transportProbe := fun b => match b with | false => 13 | true => 21."
  []
  (let [nat (u/const' "Nat" []) bool (u/const' "Bool" [])
        ctor #(b/ctor (name/from-string %) [] [] [])
        {:keys [env matcher]}
        (m/mk-matcher (c/context @test-env/env)
                      {:matcher-name "transportProbe.match_1"
                       :match-type (e/forall' "b" bool nat :default)
                       :discr-infos [(mi/discr-info)]
                       :lhss [(b/alt-lhs nil [] [(ctor "Bool.false")])
                              (b/alt-lhs nil [] [(ctor "Bool.true")])]})
        unit-alt (fn [n] (e/lam "_" (u/const' "Unit" []) (e/lit-nat n) :default))
        value (e/lam "b" bool (u/app matcher [(e/lam "_" bool nat :default) (e/bvar 0)
                                              (unit-alt 13) (unit-alt 21)]) :default)]
    (env/check-constant env (env/mk-def (name/from-string "transportProbe") []
                                        (e/forall' "b" bool nat :default) value))))

(deftest matcher-add-arg-refines-dependent-type
  (let [environment (probe-env)
        f (env/lookup! environment (name/from-string "transportProbe"))
        ctx (u/context environment)
        bool (u/const' "Bool" [])
        b (u/local-decl ctx "b" bool)
        body (e/instantiate1 (e/lam-body (:value f)) b)
        app (matcher-app/match-matcher-app? environment body)
        refl (u/app (u/const' "Eq.refl" [(lvl/succ lvl/zero)]) [bool b])
        transported (matcher-app/add-arg ctx app refl)
        term (matcher-app/to-expr transported)]
    (is (= 2 (count (:alternatives transported))))
    (is (tc/is-def-eq @ctx (u/infer-type ctx term) (u/const' "Nat" [])))
    (is (some? (env/check-constant environment
                                   (env/mk-def (name/from-string "transportProbe.checked") []
                                               (e/forall' "b" bool (u/const' "Nat" []) :default)
                                               (u/mk-lambda-fvars ctx [b] term)))))))
