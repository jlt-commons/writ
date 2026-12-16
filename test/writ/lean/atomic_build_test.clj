(ns writ.lean.atomic-build-test
  "A build of several declarations goes into the session all at once or not at all, as a
  Lean command adds its declarations to the env it returns only when it succeeds: a failed
  build leaves none of its declarations, building again after fixing the cause succeeds,
  and a build that runs alongside another neither loses the other's declarations nor keeps
  a failed one's (writ-c7d.60)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]))

(use-fixtures :once core-support/isolated-session)

(defn- has? [n] (some? (rch/statement n)))

(defn- quietly [f] (binding [*out* (java.io.StringWriter.) *err* (java.io.StringWriter.)] (f)))

(deftest a-failed-build-leaves-nothing
  (let [bad '[(a/defn AtomA.one [] Nat 1) (a/structure AtomA.S [] (x Nat)) (a/defn AtomA.two [] Nat AtomA.missing)]
        good '[(a/defn AtomA.one [] Nat 1) (a/structure AtomA.S [] (x Nat)) (a/defn AtomA.two [] Nat 2)]
        before (a/env)]
    (is (thrown? Exception (quietly #(rch/eval-forms! bad))))
    (testing "no declaration of the failed build is in the env, nor its structure's fields"
      (let [unchanged? (identical? before (a/env))] (is unchanged?))
      (is (not (has? "AtomA.one")))
      (is (not (has? "AtomA.S")))
      (is (nil? (get @a/structure-registry "AtomA.S"))))
    (testing "building again fails for the same reason, not on a leftover declaration"
      (let [msg (try (quietly #(rch/eval-forms! bad)) "" (catch Exception e (str (ex-message e) (some-> (ex-cause e) ex-message))))]
        (is (not (re-find #"already declared" msg)))))
    (testing "building again once the cause is fixed succeeds"
      (rch/eval-forms! good)
      (is (every? has? ["AtomA.one" "AtomA.S" "AtomA.two"]))
      (is (some? (get @a/structure-registry "AtomA.S"))))))

(deftest a-build-in-a-build-commits-with-the-outer-one
  (is (thrown? Exception
               (a/atomically
                (fn []
                  (rch/eval-forms! '[(a/defn AtomN.inner [] Nat 1)])
                  (is (has? "AtomN.inner") "the inner build is seen inside the outer one")
                  (rch/eval-forms! '[(a/defn AtomN.bad [] Nat AtomN.missing)])))))
  (is (not (has? "AtomN.inner")) "the outer build failed, so the inner one is gone too"))

(def ^:private gates
  "The promises of the build run-alongside is running: a half way through, b done."
  (atom nil))

(defn midway!
  "A step of build a: say a is half way, and wait for b to finish."
  []
  (let [{:keys [a-midway b-done]} @gates]
    (deliver a-midway true)
    (deref b-done 60000 nil)))

(defn- run-alongside
  "Run build a, and b (a fn) while a is half way through it (after a's first declaration,
  before its second), each on a thread of its own. [a's outcome b's outcome], an outcome
  :ok or the exception."
  [a-first a-rest b]
  (let [{:keys [a-midway b-done]} (reset! gates {:a-midway (promise) :b-done (promise)})
        go (fn [f] (future (try (quietly f) :ok (catch Throwable t t))))
        fa (go #(rch/eval-forms! (concat [a-first '(writ.lean.atomic-build-test/midway!)] a-rest)))
        fb (go #(try (deref a-midway 60000 nil) (b) (finally (deliver b-done true))))]
    [@fa @fb]))

(deftest builds-alongside-each-other
  (testing "one fails while the other succeeds: the good one's declarations stay, the failed one's do not"
    (let [[ra rb] (run-alongside '(a/defn AtomC.a1 [] Nat 1) '[(a/defn AtomC.a2 [] Nat AtomC.missing)]
                                 #(rch/eval-forms! '[(a/defn AtomC.b1 [] Nat 1) (a/defn AtomC.b2 [] Nat AtomC.b1)]))]
      (is (instance? Throwable ra))
      (is (= :ok rb))
      (is (every? has? ["AtomC.b1" "AtomC.b2"]))
      (is (not (has? "AtomC.a1")))))
  (testing "both succeed: neither loses the other's declarations"
    (let [[ra rb] (run-alongside '(a/defn AtomD.a1 [] Nat 1) '[(a/defn AtomD.a2 [] Nat AtomD.a1)]
                                 #(rch/eval-forms! '[(a/defn AtomD.b1 [] Nat 1)]))]
      (is (= [:ok :ok] [ra rb]))
      (is (every? has? ["AtomD.a1" "AtomD.a2" "AtomD.b1"]))))
  (testing "a declaration added straight to the session while a build runs is kept"
    (let [[ra rb] (run-alongside '(a/defn AtomE.a1 [] Nat 1) '[(a/defn AtomE.a2 [] Nat AtomE.missing)]
                                 #(binding [*ns* (the-ns 'writ.lean.atomic-build-test)] (eval '(a/defn AtomE.b1 [] Nat 1))))]
      (is (instance? Throwable ra))
      (is (= :ok rb))
      (is (has? "AtomE.b1"))
      (is (not (has? "AtomE.a1"))))))
