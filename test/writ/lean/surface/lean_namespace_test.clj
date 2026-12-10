(ns writ.lean.surface.lean-namespace-test
  "A namespace with :ansatz/lean metadata writes its a/defn bodies in Lean
  style, as if every name had ^:lean; ^{:lean false} opts one definition back
  into Clojure surface mode.  The setting is read from *ns* when a/defn
  expands, so it is lexical.  The kernel evaluates in place of Ansatz's
  compiled functions.

  Ported from Ansatz's test/ansatz/surface/lean_namespace_test.clj (Apache
  2.0).  See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.config :as config]
            [writ.lean.core-support :as cs :refer [runs-to?]]))

(def ^:private lean-ns 'writ.lnsopt.lean-model)
(def ^:private attr-ns 'writ.lnsopt.attr-model)
(def ^:private plain-ns 'writ.lnsopt.plain)

(defn- cleanup [f]
  (try (f) (finally (run! #(when (find-ns %) (remove-ns %)) [lean-ns attr-ns plain-ns]))))

(use-fixtures :once cs/isolated-session cleanup)

(defn- load-source! [source]
  (binding [*ns* (the-ns 'writ.lean.surface.lean-namespace-test)]
    (load-string source)))

(defn- outcome
  "Evaluate `form` with namespace `ns-sym` current: :accepted, or the refusal reason."
  [ns-sym form]
  (try (binding [*ns* (the-ns ns-sym)] (eval form))
       :accepted
       (catch Exception t
         (or (some #(let [d (ex-data %)] (when (= :clj/refused (:kind d)) (:reason d)))
                   (take-while some? (iterate ex-cause t)))
             (throw t)))))

(deftest lean-namespace-accepts-lean-style-bodies
  (load-source! "(ns ^:ansatz/lean writ.lnsopt.lean-model (:require [writ.lean.core :as a]))
                 (a/defn ^Nat lnsopt-sub [^Nat a ^Nat b] (- a b))")
  (is (config/lean-namespace? lean-ns))
  (testing "Nat `-` with no guard is accepted and keeps Lean's truncation"
    (is (runs-to? '(lnsopt-sub 3 5) 0))
    (is (runs-to? '(lnsopt-sub 5 3) 2)))
  (testing "forms evaluated with the namespace current see the same setting"
    (is (= :accepted (outcome lean-ns '(writ.lean.core/defn ^Nat lnsopt-sub-repl [^Nat a] (- a 1)))))
    (is (runs-to? '(lnsopt-sub-repl 0) 0)))
  (testing "^{:lean false} on a name opts that definition back into Clojure surface mode"
    (is (= :nat-sub-may-be-negative
           (outcome lean-ns '(writ.lean.core/defn ^{:lean false} ^Nat lnsopt-sub-clj [^Nat a ^Nat b]
                               (- a b)))))
    (is (= :accepted
           (outcome lean-ns '(writ.lean.core/defn ^{:lean false} ^Nat lnsopt-sub-guarded [^Nat a ^Nat b]
                               (if (<= b a) (- a b) 0)))))
    (is (runs-to? '(lnsopt-sub-guarded 5 3) 2)))
  (testing "^:lean in a lean namespace is still Lean style"
    (is (= :accepted (outcome lean-ns '(writ.lean.core/defn ^:lean ^Nat lnsopt-sub-explicit [^Nat a ^Nat b]
                                         (- a b)))))))

(deftest attribute-map-spelling
  (load-source! "(ns writ.lnsopt.attr-model {:ansatz/lean true} (:require [writ.lean.core :as a]))
                 (a/defn ^Nat lnsopt-attr-sub [^Nat a ^Nat b] (- a b))")
  (is (config/lean-namespace? attr-ns))
  (is (runs-to? '(lnsopt-attr-sub 3 5) 0)))

(deftest other-namespaces-are-unaffected
  (load-source! "(ns ^:ansatz/lean writ.lnsopt.lean-model (:require [writ.lean.core :as a]))")
  (load-source! "(ns writ.lnsopt.plain (:require [writ.lean.core :as a]))")
  (is (not (config/lean-namespace? plain-ns)))
  (is (= :nat-sub-may-be-negative
         (outcome plain-ns '(writ.lean.core/defn ^Nat lnsopt-plain-sub [^Nat a ^Nat b] (- a b)))))
  (is (= :nat-sub-may-be-negative
         (outcome 'writ.lean.surface.lean-namespace-test
                  '(writ.lean.core/defn ^Nat lnsopt-test-ns-sub [^Nat a ^Nat b] (- a b)))))
  (testing "^:lean still opts a single definition out in a Clojure namespace"
    (is (= :accepted (outcome plain-ns '(writ.lean.core/defn ^:lean ^Nat lnsopt-plain-lean [^Nat a ^Nat b]
                                          (- a b)))))))
