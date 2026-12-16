(ns writ.lean.tactic.simp-fun-info-test
  "simp's FunInfo cache answers for the env it is asked about, also with two envs in use at
  once: it was one cache, emptied whenever the env asked about changed, so a FunInfo computed
  in one env could be stored after the other had emptied the cache and be read in that one."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.expr :as e]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]
            [writ.lean.tactic.simp :as simp]
            [writ.lean.tc :as tc]))

(use-fixtures :once core-support/isolated-session)

(defn- env-with [form]
  (let [base (a/env)]
    (try (rch/eval-forms! [form]) (a/env)
         (finally (a/init! base)))))

(def ^:private fun-info @#'simp/get-fun-info)

(defn- info [env] (fun-info (tc/mk-tc-state env) env (e/const' (name/from-string "FunInfo.f") []) 1))

(defn- is-prop [env] (-> (info env) :param-infos first :is-prop))

(deftest each-env-gets-its-own-fun-info
  (let [nat-f '(a/defn FunInfo.f [x :- Nat] Nat x)
        proof-f '(a/defn FunInfo.f [h :- True] Nat 0)]
    (is (= [false true] [(is-prop (env-with nat-f)) (is-prop (env-with proof-f))]) "asked one at a time")
    ;; fresh envs, nothing cached: a computes its FunInfo while b computes and caches its own
    (let [env-a (env-with nat-f)
          env-b (env-with proof-f)
          a-inside (promise) b-done (promise)
          infer @#'simp/safe-infer]
      (with-redefs [simp/safe-infer (fn [st x]
                                      (when (identical? (:env st) env-a)
                                        (deliver a-inside true)
                                        (deref b-done 60000 nil))
                                      (infer st x))]
        (let [fa (future (is-prop env-a))
              _ (deref a-inside 60000 nil)
              fb (future (try (is-prop env-b) (finally (deliver b-done true))))]
          (is (= [false true] [@fa @fb]))
          (is (true? (is-prop env-b)) "b's FunInfo, not the one a computed alongside it"))))))
