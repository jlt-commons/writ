(ns writ.rejects-test
  "Implementations a spec names as wrong must be told apart by its laws."
  (:require [clojure.test :refer [deftest is]]
            [writ.spec :as spec]))

(deftest a-spec-that-cannot-tell-a-rejected-implementation-fails
  (let [r (spec/check 'writ.spec-demo.sort-sets-spec {:seed 42})]
    (is (not (:ok r)))
    (is (re-find #"does not pin down `isort`" (:message r)) (:message r))
    (is (re-find #"the implementation the spec rejects" (:message r)) (:message r))
    (is (re-find #"distinct" (:message r)) "the report shows which one got through")))

(deftest a-spec-that-tells-them-apart-passes
  (let [r (spec/check 'writ.spec-demo.sort-rejects-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (some #(= :named-wrong (:kind %))
              (:rejected (first (filter #(= 'isort (:fn %)) (:rejected r)))))
        "each rejected implementation counts among the stand-ins the laws turned away")))

(deftest rejects-needs-a-signed-fn-and-a-fn-of-its-arity
  (is (thrown-with-msg? Exception #"needs \(ann nope"
        (eval '(do (ns writ.rejects-test.s1 (:require [writ.spec :refer [spec rejects]]))
                   (spec writ.spec-demo.sort {:test false})
                   (rejects nope (fn [xs] xs))))))
  (is (thrown-with-msg? Exception #"takes \(fn \[x\] \.\.\.\)"
        (eval '(do (ns writ.rejects-test.s2 (:require [writ.spec :refer [spec ann rejects]]))
                   (spec writ.spec-demo.sort {:test false})
                   (ann isort [(List Nat) -> (List Nat)])
                   (rejects isort (fn [xs ys] xs)))))))

(deftest rejects-runs-when-adequacy-is-off
  (let [r (spec/check 'writ.spec-demo.sort-sets-spec {:seed 42 :adequacy false})]
    (is (not (:ok r)))
    (is (re-find #"the implementation the spec rejects" (:message r)) (:message r))
    (is (not (re-find #"always returns" (:message r))) "no other stand-in is judged")))

(deftest rejects-is-judged-before-the-code-exists
  (let [r (spec/check 'writ.spec-demo.unwritten-sort-spec {:seed 42})]
    (is (:no-code r))
    (is (not (:spec-ok r)))
    (is (re-find #"no law tells `isort` from the implementation the spec rejects" (:message r)) (:message r)))
  (let [r (spec/check 'writ.spec-demo.unwritten-count-spec {:seed 42})]
    (is (:no-code r))
    (is (:spec-ok r) (:message r))))
