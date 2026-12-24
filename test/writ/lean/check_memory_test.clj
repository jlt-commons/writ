(ns writ.lean.check-memory-test
  "A kernel check leaves nothing of its own behind in the process: its models and theorems,
  with their proof terms, go when it ends. collect-axioms's caches kept every check's
  declarations, about 60 KB each, until 200,000 of them, so a process checking spec after
  spec with the kernel grew past 10 GB (writ-c7d.164)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core :as a]
            [writ.spec :as spec]))

(defn- own-declarations
  "The declarations the process's caches hold that are no check's shared ones, past those in
  `before` (what other tests in this process left there, by identity)."
  [^java.util.IdentityHashMap before]
  (remove #(or (.containsKey before %) (#'kl/shared-declaration? %)) (a/cached-declarations)))

(defn- checked [s]
  (->> (:laws (spec/check s {:seed 1 :adequacy false :cache false :kernel {}}))
       (filter #(= :kernel-checked (get-in % [:kernel :status])))
       count))

(deftest a-check-keeps-none-of-its-own-declarations
  (let [before (java.util.IdentityHashMap.)]
    (doseq [d (a/cached-declarations)] (.put before d true))
    (testing "the checks prove what they did"
      (is (= 4 (checked 'writ.spec-demo.acct-lit-spec)))
      (is (= 6 (checked 'writ.spec-demo.account-spec))))
    (testing "and the process's caches hold Init's, the model's and the lemmas', nothing of theirs"
      (is (seq (a/cached-declarations)))
      (is (empty? (own-declarations before)) (pr-str (take 5 (map :name (own-declarations before))))))))
