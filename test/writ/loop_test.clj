(ns writ.loop-test
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is]]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.spec :as spec]))

(defn- report [target]
  (spec/check 'writ.spec-demo.loop-count-spec {:target target :seed 42}))

(defn- static-report [spec-ns target]
  (#'writ.spec.static/static-check (#'writ.spec.instrument/entry spec-ns target nil)))

(deftest the-canonical-loop-satisfies-its-contract
  (let [r (report 'writ.spec-demo.loop-count)]
    (is (:ok r) (:message r))))

(deftest positional-spec-binders-can-differ-from-implementation-names
  (let [r (report 'writ.spec-demo.loop-count-positional)]
    (is (:ok r) (:message r))))

(deftest a-wrong-initial-value-fails-on-entry
  (let [r (report 'writ.spec-demo.loop-count-entry)
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"loop invariant fails on entry" error))
    (is (re-find #"counterexample" error))
    (is (re-find #"initial" error))))

(deftest a-wrong-recurred-value-fails-preservation
  (let [r (report 'writ.spec-demo.loop-count-preserve)]
    (is (not (:ok r)))
    (is (re-find #"loop invariant.*preserv" (get-in r [:static :error])))))

(deftest an-equal-measure-fails-termination
  (let [r (report 'writ.spec-demo.loop-count-equal)
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"does not decrease" error))
    (is (re-find #"counterexample" error))
    (is (re-find #"nonnegative and strictly smaller" error))))

(deftest a-negative-next-measure-fails-termination
  (let [r (report 'writ.spec-demo.loop-count-exit)]
    (is (not (:ok r)))
    (is (re-find #"does not decrease" (get-in r [:static :error])))))

(deftest a-wrong-return-expression-fails-exit-ensures
  (let [r (report 'writ.spec-demo.loop-count-return)
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"loop exit.*ensures" error))
    (is (re-find #"counterexample" error))
    (is (re-find #"return expression" error))))

(deftest an-invariant-too-weak-for-exit-is-rejected
  (let [r (spec/check 'writ.spec-demo.loop-weak-spec {:seed 42})]
    (is (not (:ok r)))
    (is (re-find #"loop exit.*ensures" (get-in r [:static :error])))))

(deftest a-later-lexicographic-component-can-decrease
  (let [r (spec/check 'writ.spec-demo.loop-lex-spec {:seed 42})]
    (is (:ok r) (:message r))))

(deftest a-recurred-nat-binding-must-stay-nonnegative
  (let [r (spec/check 'writ.spec-demo.loop-nat-spec {:seed 42})
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"does not keep a Nat binding nonnegative" error))
    (is (re-find #"counterexample" error))))

(deftest a-loop-without-recur-is-a-shape-error
  (let [r (report 'writ.spec-demo.loop-no-recur)]
    (is (not (:ok r)))
    (is (re-find #"continue branch.*recur" (get-in r [:static :error])))))

(deftest nested-recur-is-rejected-rather-than-skipped
  (let [r (report 'writ.spec-demo.loop-nested-recur)]
    (is (not (:ok r)))
    (is (re-find #"one tail `recur`" (get-in r [:static :error])))))

(deftest recur-in-the-else-branch-uses-the-negated-guard
  (let [r (report 'writ.spec-demo.loop-reversed)]
    (is (:ok r) (:message r))))

(deftest a-bad-reversed-loop-fails-with-the-negated-recur-guard
  (let [r (static-report 'writ.spec-demo.loop-count-spec 'writ.spec-demo.loop-reversed-bad)]
    (is (not (:ok r)))
    (is (re-find #"does not decrease" (:error r)))
    (is (re-find #":not \[:< i n\]" (:error r)))))

(deftest positional-substitution-does-not-capture-user-names
  (let [r (spec/check 'writ.spec-demo.loop-capture-spec {:seed 42})]
    (is (not (:ok r)))
    (is (re-find #"loop invariant.*preserv" (get-in r [:static :error])))))

(deftest measure-substitution-does-not-capture-user-names
  (let [r (spec/check 'writ.spec-demo.loop-binding-name-spec {:seed 42})]
    (is (:ok r) (:message r))))

(deftest macro-expanded-nested-loops-keep-structural-checking
  (let [r (spec/check 'writ.spec-demo.loop-macro-spec {:seed 42})]
    (is (not (:ok r)))
    (is (re-find #"does not descend" (get-in r [:static :error])))))

(deftest macro-loops-in-initializers-keep-structural-checking
  (let [r (spec/check 'writ.spec-demo.loop-initializer-macro-spec {:seed 42})]
    (is (not (:ok r)))
    (is (re-find #"does not descend" (get-in r [:static :error])))))

(deftest multiple-parameters-replay-their-exact-law
  (let [r (spec/check 'writ.spec-demo.loop-add-spec {:seed 42})
        evidence (:writ.spec/proof-evidence r)]
    (is (:ok r) (:message r))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))))

(deftest the-exit-certificate-is-law-and-bundle-evidence
  (let [r (report 'writ.spec-demo.loop-count)
        law (first (filter #(= 'count-to:ensures (:law %)) (:laws r)))
        evidence (:writ.spec/proof-evidence r)]
    (is (:ok r) (:message r))
    (is (= :proved (:status law)))
    (is (pos? (:trials law)))
    (is (seq (:rejected r)))
    (is (= :loop (get-in evidence [:laws 0 :kind])))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))
    (let [roundtrip (edn/read-string (pr-str evidence))]
      (is (:ok (bundle/verify roundtrip)) (pr-str (bundle/verify roundtrip))))
    (let [tampered (assoc-in evidence [:laws 0 :certificates :exit :certificate] {:by :not-a-proof})
          tampered (assoc tampered :id (canonical/content-id (dissoc tampered :id)))]
      (is (not (:ok (bundle/verify tampered)))))
    (let [forged (assoc-in evidence [:laws 0 :args :prop]
                           '(forall [n Nat] (= (writ.spec-demo.loop-count/count-to n) 0)))
          forged (assoc forged :id (canonical/content-id (dissoc forged :id)))]
      (is (not (:ok (bundle/verify forged)))))
    (let [broadened (assoc-in evidence [:laws 0 :args :prop]
                              '(forall [n Int] (= (writ.spec-demo.loop-count/count-to n) n)))
          broadened (assoc broadened :id (canonical/content-id (dissoc broadened :id)))]
      (is (not (:ok (bundle/verify broadened)))))))


;; --- what a loop leaves out is inferred --------------------------------------

(deftest an-omitted-loop-measure-is-read-off-the-guard
  (let [r (spec/check 'writ.spec-demo.loop-inferred-spec {:seed 42})
        evidence (:writ.spec/proof-evidence r)]
    (is (:ok r) (:message r))
    (is (= :proved (:status (first (filter #(= 'count-to:ensures (:law %)) (:laws r))))))
    (is (= '[(- n i)] (get-in evidence [:laws 0 :loop :spec :opts :decreases])))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))
    (is (re-find #"decreases: read off the loop guard"
                 (spec/plan 'writ.spec-demo.loop-inferred-spec)))))

(deftest an-invariant-need-not-restate-that-a-nat-binding-stays-nonnegative
  (let [r (spec/check 'writ.spec-demo.loop-lean-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (first (filter #(= 'count-to:ensures (:law %)) (:laws r))))))))

(deftest a-loop-with-no-spec-terminates-by-its-guard
  (is (:ok (:static (spec/check 'writ.spec-demo.loop-stride-spec {:seed 42})))))

(deftest a-loop-whose-guard-gives-no-measure-is-still-rejected
  (let [r (spec/check 'writ.spec-demo.loop-stuck-spec {:seed 42})]
    (is (not (:ok r)))
    (is (re-find #"does not descend.*:decreases measure" (get-in r [:static :error])))))

(deftest a-loop-spec-must-say-something
  (is (thrown-with-msg? Exception #"neither :invariant nor :decreases"
        (macroexpand-1 '(writ.spec/loop-spec f [i] {})))))


;; --- loops that never stop are not certified ---------------------------------

(deftest non-integer-loop-bindings-get-no-integer-measure
  ;; (/ n 2) is a ratio and (double n) a double: (mod x 1) never reaches 0
  (doseq [s '[writ.spec-demo.loop-ratio-spec writ.spec-demo.loop-double-spec]]
    (require s)
    (is (not (:ok (:static (spec/check s {:seed 42})))) (str s))))

(deftest a-macro-loop-in-the-exit-branch-cannot-swap-the-branches
  (doseq [s '[writ.spec-demo.loop-macro-exit-spec writ.spec-demo.loop-macro-exit-ls-spec]]
    (require s)
    (is (not (:ok (:static (spec/check s {:seed 42})))) (str s))))

(deftest a-recur-written-by-a-macro-is-counted
  (doseq [s '[writ.spec-demo.loop-recur-macro-spec writ.spec-demo.loop-recur-macro-ls-spec]]
    (require s)
    (let [r (spec/check s {:seed 42})]
      (is (not (:ok (:static r))) (str s)))))
