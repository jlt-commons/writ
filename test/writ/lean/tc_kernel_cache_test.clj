(ns writ.lean.tc-kernel-cache-test
  "The meta layer's kernel checkers (writ.lean.tc/kernel-tc): a state keeps one per local
  context it compared terms in, and a long proof search makes a fresh context under every
  binder it enters. Kept for good, they held gigabytes in one check that the heartbeat
  budget never saw (writ-c7d.136, writ-c7d.137)."
  (:require [clojure.test :refer [deftest is]]
            [writ.lean.env :as env]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.reduce :as red]
            [writ.lean.tc :as tc]))

(defn- used-bytes []
  (System/gc)
  (let [r (Runtime/getRuntime)] (- (.totalMemory r) (.freeMemory r))))

(deftest a-state-keeps-a-bounded-number-of-kernel-checkers
  ;; 3000 contexts, each a new local: about 5 KB a checker, 15 MB kept before.  The bound is
  ;; lowered so a few thousand contexts pass it
  (binding [tc/*kernel-tcs-kept* 64]
    (let [st (tc/mk-tc-state (env/empty-env))
          ty (e/sort' (lvl/succ lvl/zero))
          before (used-bytes)]
      (doseq [i (range 3000)]
        (let [id (+ 100 i)
              st' (tc/attach-lctx st (red/lctx-add-local (:lctx st) id "x" ty))]
          (is (tc/is-def-eq st' (e/fvar id) (e/fvar id)))))
      (is (< (- (used-bytes) before) 3000000))
      ;; the state is still in use, so what it keeps is still held
      (is (tc/is-def-eq st ty ty)))))
