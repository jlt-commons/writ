(ns writ.loop-test
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [writ.book]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.loop]
            [writ.spec :as spec]
            [writ.spec.surface]))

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

(deftest a-nested-recur-is-certified-under-its-path
  ;; the invariant (= sum i) makes the second arm unreachable, so both
  ;; arms preserve it
  (let [r (report 'writ.spec-demo.loop-nested-recur)]
    (is (:ok r) (:message r))))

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


;; --- a continue part with several recurs -------------------------------------

(defn- arms-report [target]
  (spec/check 'writ.spec-demo.loop-arms-spec {:target target :seed 42}))

(deftest two-recur-arms-that-both-decrease-are-certified
  (let [r (arms-report 'writ.spec-demo.loop-arms)
        evidence (:writ.spec/proof-evidence r)]
    (is (:ok r) (:message r))
    (is (= :proved (:status (first (filter #(= 'pairs:ensures (:law %)) (:laws r))))))
    (is (= 2 (count (get-in evidence [:laws 0 :certificates :termination]))))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))))

(deftest an-arm-whose-recur-does-not-decrease-fails-and-is-named
  (let [r (arms-report 'writ.spec-demo.loop-arms-stall)
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"recur does not decrease the loop measure" error))
    (is (re-find #"recur 1 of 2" error) error)
    (is (re-find #"\(recur i \(inc k\)\)" error) error)
    (is (re-find #"\(>= i 2\)" error) error)))

(deftest an-arm-that-breaks-the-invariant-fails-and-is-named
  (let [r (arms-report 'writ.spec-demo.loop-arms-break)
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"loop invariant is not preserved" error))
    (is (re-find #"recur 2 of 2" error) error)
    (is (re-find #"\(not \(>= i 2\)\)" error) error)))

(deftest a-recur-under-a-let-in-an-arm-is-certified
  (let [r (spec/check 'writ.spec-demo.loop-arms-let-spec {:seed 42})
        evidence (:writ.spec/proof-evidence r)]
    (is (:ok r) (:message r))
    (is (= :proved (:status (first (filter #(= 'drain:ensures (:law %)) (:laws r))))))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))))

(deftest a-case-event-loop-proves-a-decrease-law-per-arm
  (let [r (spec/check 'writ.spec-demo.loop-events-spec {:seed 42})
        names (set (map :law (:laws r)))]
    (is (:ok r) (:message r))
    (is (= '#{tally:loop-decreases:1 tally:loop-decreases:2
              tally:loop-decreases:3 tally:loop-decreases:4}
           (set (filter #(re-find #"loop-decreases" (str %)) names))))
    (is (every? #(= :proved (:status %))
                (filter #(re-find #"loop-decreases" (str (:law %))) (:laws r))))
    (is (:ok (bundle/verify (:writ.spec/proof-evidence r))))))

(deftest multi-recur-loops-terminate-with-no-spec
  (doseq [t '[writ.spec-demo.loop-arms writ.spec-demo.loop-arms-let]
          :let [form (last (writ.book/read-forms (writ.spec.surface/source-url t)))]]
    (require t)
    (binding [writ.loop/*target* t]
      (is (true? (writ.loop/terminates? form {:params '[Nat] :ret 'Nat})) (str t))))
  (let [t 'writ.spec-demo.loop-arms-stall]
    (require t)
    (binding [writ.loop/*target* t]
      (is (not (writ.loop/terminates? (last (writ.book/read-forms (writ.spec.surface/source-url t)))
                                      {:params '[Nat] :ret 'Nat}))))))

(deftest an-event-loop-arm-that-breaks-a-nat-binding-fails-and-is-named
  (let [r (spec/check 'writ.spec-demo.loop-events-spec {:target 'writ.spec-demo.loop-events-dec :seed 42})
        error (get-in r [:static :error])]
    (is (not (:ok r)))
    (is (re-find #"does not keep a Nat binding nonnegative at recur 2 of 4" error) error)
    (is (re-find #"\(= \(first evs\) :dec\)" error) error)))

(deftest multi-recur-loops-with-no-loop-spec-pass-the-static-check
  (doseq [s '[writ.spec-demo.loop-arms-bare-spec writ.spec-demo.loop-events-bare-spec]]
    (require s)
    (let [r (spec/check s {:seed 42})]
      (is (:ok r) (str s " " (:message r)))))
  (let [r (spec/check 'writ.spec-demo.loop-arms-bare-spec
                      {:target 'writ.spec-demo.loop-arms-stall :seed 42})]
    (is (not (:ok r)))
    (is (re-find #"does not descend" (get-in r [:static :error])))))

(deftest a-loop-switching-on-a-state-keyword-is-certified
  ;; (= state :idle) reads a binding the solver cannot type; that path
  ;; test is left out of the hypotheses rather than failing the loop
  (let [r (spec/check 'writ.spec-demo.loop-states-spec {:seed 42})]
    (is (:ok r) (:message r))
    (is (= :proved (:status (first (filter #(= 'busy-trips:ensures (:law %)) (:laws r))))))))

(deftest a-deferred-measure-leaves-out-a-test-on-a-state-binding
  (let [r (spec/check 'writ.spec-demo.loop-states-via-spec {:seed 42})
        evidence (:writ.spec/proof-evidence r)
        laws (filter #(re-find #"loop-decreases" (str (:law %))) (:laws evidence))]
    (is (:ok r) (:message r))
    (is (= '[busy-trips:loop-decreases:1 busy-trips:loop-decreases:2] (sort (map :law laws))))
    (is (not (re-find #"state" (pr-str (map #(get-in % [:args :prop]) laws)))))
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))
    (testing "a bundle missing one arm's law is refused"
      (let [dropped (update evidence :laws (fn [ls] (vec (remove #(= 'busy-trips:loop-decreases:2 (:law %)) ls))))
            dropped (assoc dropped :id (canonical/content-id (dissoc dropped :id)))
            v (bundle/verify dropped)]
        (is (not (:ok v)))
        (is (re-find #"loop-decreases:2" (pr-str v)))))))

(deftest a-bundle-must-state-the-loop-measure-law-the-loop-gives
  ;; tally-counts' proof filed under the measure law's name replays, but
  ;; it does not say the measure decreases
  (let [evidence (:writ.spec/proof-evidence (spec/check 'writ.spec-demo.loop-lemma-count-spec {:seed 42}))
        counts (first (filter #(= 'tally-counts (:law %)) (:laws evidence)))
        forged (update evidence :laws
                       (fn [ls] (mapv #(if (= 'tally:loop-decreases:1 (:law %))
                                         (assoc counts :law 'tally:loop-decreases:1)
                                         %)
                                      ls)))
        forged (assoc forged :id (canonical/content-id (dissoc forged :id)))
        v (bundle/verify forged)]
    (is (:ok (bundle/verify evidence)) (pr-str (bundle/verify evidence)))
    (is (not (:ok v)))
    (is (re-find #"tally:loop-decreases:1 does not state what the spec gives" (pr-str v)) (pr-str v))))
