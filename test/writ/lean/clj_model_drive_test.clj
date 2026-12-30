(ns writ.lean.clj-model-drive-test
  "Kernel modelling of writ.spec.values/drive (and writ.spec/drive), CljM.prStr soundness,
   and recursive callees taking higher-order function arguments (writ-3pl.5.1.20 / #218)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.bundle.kernel :as bk]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.sources :as sources]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.values :as values]
            [writ.spec-demo.kernel-drive]
            [writ.spec-demo.vend]
            [writ.spec-demo.vend-spec]))

(use-fixtures :once core-support/isolated-session)

(def ^:private KD 'writ.spec-demo.kernel-drive)
(def ^:private std-axioms kl/allowed-axioms)

(defn- check-batch
  "Check a map/seq of [law-sym prop] pairs in one check-laws session (reusing shared op lemmas)
   and return {law-sym kernel-entry}."
  [pairs & [tenv]]
  (let [rows (mapv (fn [[nm prop]] {:law nm :status :tested :prop prop}) pairs)
        {:keys [results evidence]} (kl/check-laws KD rows (or tenv {}) {})]
    {:by (into {} (map (juxt :law :kernel)) results)
     :evidence evidence}))

(defn- assert-checked-std! [k label]
  (is (= :kernel-checked (:status k)) (str label ": " (pr-str k)))
  (is (some? (:axioms k)) (str label ": missing :axioms"))
  (is (every? std-axioms (:axioms k)) (str label ": non-standard axioms " (pr-str (:axioms k)))))

(defn- assert-refused! [k label]
  (is (= :not-checked (:status k)) (str label ": false law must be refused, got " (pr-str k)))
  (is (contains? #{:script-failed :budget} (:reason k))
      (str label ": expected :script-failed or :budget, got " (pr-str k))))

(defn- assert-script-failed! [k label]
  (is (= :not-checked (:status k)) (str label ": false law must be refused, got " (pr-str k)))
  (is (= :script-failed (:reason k))
      (str label ": expected :script-failed (not budget exhaustion), got " (pr-str k))))

;; ── CljM.prStr soundness against Jolt ──────────────────────────────────────────────────

(deftest pr-str-model-agrees-with-jolt
  (kl/ensure-session!)
  (testing "claimed values agree exactly with Jolt's pr-str"
    (doseq [x [nil true false 0 1 -42 Long/MAX_VALUE Long/MIN_VALUE
               (+ Long/MAX_VALUE 1) (- Long/MIN_VALUE 1)
               "" "hi" "a\"b\\c\nd\te\rf\bg" "café"
               :ok :ns/kw 'sym 'ns/sym
               [] [1] [:Do :req] [1 [2 "a\"b" nil]]
               () (list 1 2) (seq [1 2 3])]]
      (let [claim (m/evaluate (list 'CljM.prStr (m/encode x)))]
        (is (= {:some (pr-str x)} claim) (pr-str x)))))
  (testing "unclaimed values return none (no fabrication)"
    (doseq [x [1.5 {:a 1} #{1 2} \a]]
      (let [claim (m/evaluate (list 'CljM.prStr (m/encode x)))]
        (is (nil? claim) (str "expected no claim for " (pr-str x) ", got " (pr-str claim)))))))

;; ── Source resolution and writ-own boundary ────────────────────────────────────────────

(deftest drive-is-exempt-from-writ-own-while-other-writ-fns-stay-refused
  (is (some? (sources/find-source #'writ.spec.values/drive)))
  (is (some? (sources/find-source #'writ.spec/drive)))
  (is (= (:form (sources/find-source #'writ.spec.values/drive))
         (:form (sources/find-source #'writ.spec/drive))))
  (is (nil? (sources/find-source #'writ.spec.values/check-runners))
      "other writ.spec.values fns remain unmodelled")
  (is (= 1000 @#'values/max-steps)
      "model step limit matches writ.spec.values/max-steps"))

;; ── End-to-end vend-spec through spec/check {:kernel {}} ───────────────────────────────

(deftest vend-spec-checks-through-the-kernel
  (let [r (spec/check 'writ.spec-demo.vend-spec {:seed 42 :kernel {}})
        by (into {} (map (juxt :law identity)) (:laws r))]
    (is (:ok r) (:message r))
    (doseq [l '[pays-when-every-effect-succeeds
                reserves-then-charges
                a-failed-charge-answers-payment-down
                no-stock-charges-nothing
                start:total
                step:total]]
      (assert-checked-std! (:kernel (by l)) (str l)))))

;; ── Positive drive laws (writ.spec.values/drive and writ.spec/drive) ───────────────────

(deftest drive-positive-and-malformed-step-laws-check-on-standard-axioms
  (let [laws [['done-immediate
               '(forall [x Int]
                  (= {:result x :requests []}
                     (writ.spec.values/drive [:Done x] writ.spec-demo.vend/step (fn [_] :ok))))]
              ['done-one-elem
               '(forall [x Nat]
                  (= {:result nil :requests []}
                     (writ.spec.values/drive [:Done] writ.spec-demo.vend/step (fn [_] x))))]
              ['multi-all-ok
               '(forall [x Nat]
                  (= {:result [:Committed x :ok]
                      :requests [[:Fetch x] [:Check x] [:Commit x]]}
                     (writ.spec/drive (writ.spec-demo.kernel-drive/multi-start x)
                                      writ.spec-demo.kernel-drive/multi-step
                                      (fn [_] :ok))))]
              ['multi-fail-s2
               '(forall [x Nat]
                  (= {:result [:Failed :s2]
                      :requests [[:Fetch x] [:Check x]]}
                     (writ.spec.values/drive (writ.spec-demo.kernel-drive/multi-start x)
                                             writ.spec-demo.kernel-drive/multi-step
                                             (fn [req] (if (= :Check (first req)) :bad :ok)))))]
              ['via-helper
               '(forall [s String q Nat c String a Nat]
                  (= [:Paid a] (:result (writ.spec-demo.kernel-drive/run-vend-ok s q c a))))]
              ['capture-s
               '(forall [s String]
                  (= {:result [:Committed 1 s]
                      :requests [[:Fetch 1] [:Check 1] [:Commit 1]]}
                     (writ.spec.values/drive (writ.spec-demo.kernel-drive/multi-start 1)
                                             writ.spec-demo.kernel-drive/multi-step
                                             (fn [req] (if (= :Commit (first req)) s :ok)))))]
              ['malformed-two-elem
               '(forall [x Nat]
                  (= {:error "a step is [:Do request state] or [:Done result], had [:Do :req]"
                      :requests []}
                     (writ.spec.values/drive [:Do :req] writ.spec-demo.vend/step (fn [_] x))))]
              ['malformed-four-elem
               '(forall [x Nat]
                  (= {:error "a step is [:Do request state] or [:Done result], had [:Do :r :s :extra]"
                      :requests []}
                     (writ.spec/drive [:Do :r :s :extra] writ.spec-demo.vend/step (fn [_] x))))]
              ['malformed-string
               '(forall [x Nat]
                  (= {:error "a step is [:Do request state] or [:Done result], had \"bad\""
                      :requests []}
                     (writ.spec.values/drive "bad" writ.spec-demo.vend/step (fn [_] x))))]
              ['malformed-after-one
               '(forall [x Nat]
                  (= {:error "a step is [:Do request state] or [:Done result], had [:Do :only-two]"
                      :requests [[:Fetch x]]}
                     (writ.spec.values/drive (writ.spec-demo.kernel-drive/multi-start x)
                                             writ.spec-demo.kernel-drive/bad-after-one-step
                                             (fn [_] :ok))))]
              ['malformed-symbolic
               '(forall [s String n Nat]
                  (let [r (writ.spec.values/drive [:Bad s n] writ.spec-demo.vend/step (fn [_] :ok))]
                    (and (string? (:error r)) (= [] (:requests r)))))]]
        {:keys [by evidence]} (check-batch laws)]
    (doseq [[nm _] laws]
      (assert-checked-std! (get by nm) (str nm)))
    (testing "bundle kernel verifier independently replays the exported drive proofs"
      (let [v (bk/verify evidence (set (map first laws)))]
        (is (:ok v) (pr-str v))
        (is (= (mapv first laws) (:kernel-checked v)))))))

;; ── Recursive callees taking higher-order function arguments ───────────────────────────

(deftest recursive-callees-taking-fns-check-through-the-kernel
  (let [laws [['apply-n-inc
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 3) (writ.spec-demo.kernel-drive/apply-n 3 inc x))))]
              ['apply-n-inline
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 6) (writ.spec-demo.kernel-drive/apply-n 3 (fn [v] (+ v 2)) x))))]
              ['apply-n-binder
               '(forall [f (-> Nat Nat) x Nat]
                  (= (f (f x)) (writ.spec-demo.kernel-drive/apply-n 2 f x)))]
              ['all-match-total
               '(forall [p (-> Nat Bool) xs (List Nat)]
                  (boolean? (writ.spec-demo.kernel-drive/all-match? p xs)))]
              ['all-match-nat-nonneg
               '(forall [xs (List Nat)]
                  (writ.spec-demo.kernel-drive/all-match? (fn [x] (>= x 0)) xs))]
              ['my-drive-vend
               '(forall [s String q Nat c String a Nat]
                  (= [:Paid a]
                     (writ.spec-demo.kernel-drive/my-drive (writ.spec-demo.vend/start s q c a)
                                                           writ.spec-demo.vend/step
                                                           (fn [_] :ok))))]
              ['fold-down-sum
               '(forall [n Nat]
                  (=> (= n 3)
                      (= 6 (writ.spec-demo.kernel-drive/fold-down n +))))]
              ['ping-pong
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 4) (writ.spec-demo.kernel-drive/ping 4 inc x))))]
              ['alt-n-swap
               '(forall [b Bool]
                  (= (if b 5 15)
                     (writ.spec-demo.kernel-drive/alt-n 3 (fn [v] (+ v 2)) (fn [v] (+ v 1)) (if b 0 10))))]
              ['alt-n-monotone
               '(forall [x Nat]
                  (=> (<= x 1000)
                      (<= x (writ.spec-demo.kernel-drive/alt-n 3 (fn [v] (+ v 2)) (fn [v] (+ v 1)) x))))]
              ['alias-recur
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 2) (writ.spec-demo.kernel-drive/alias-recur 2 inc x))))]
              ['variadic-recur-hof-identity
               '(forall [x Nat]
                  (= 2 (writ.spec-demo.kernel-drive/drop-rest-apply identity 1 :a :b :c)))]
              ['variadic-recur-hof-inc
               '(forall [x Nat]
                  (= 3 (writ.spec-demo.kernel-drive/drop-rest-apply inc 1 :a :b :c)))]
              ['fixed-vs-variadic-hof
               '(forall [x Nat]
                  (= 74 (writ.spec-demo.kernel-drive/fixed-vs-variadic inc 10 20)))]
              ['hof-to-non-group-val-arity
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 12) (writ.spec-demo.kernel-drive/hof-to-val-arity 2 inc x))))]
              ['fixed-vs-variadic-val
               '(forall [x Nat]
                  (= 106 (writ.spec-demo.kernel-drive/fixed-vs-variadic-val 1 2 3)))]]
        {:keys [by evidence]} (check-batch laws)]
    (is (= 2 (writ.spec-demo.kernel-drive/drop-rest-apply identity 1 :a :b :c)))
    (is (= 3 (writ.spec-demo.kernel-drive/drop-rest-apply inc 1 :a :b :c)))
    (is (= 74 (writ.spec-demo.kernel-drive/fixed-vs-variadic inc 10 20)))
    (is (= 17 (writ.spec-demo.kernel-drive/hof-to-val-arity 2 inc 5)))
    (is (= 106 (writ.spec-demo.kernel-drive/fixed-vs-variadic-val 1 2 3)))
    (doseq [[nm _] laws]
      (assert-checked-std! (get by nm) (str nm)))
    (testing "bundle kernel verifier independently replays the exported recursive-HOF proofs"
      (let [v (bk/verify evidence (set (map first laws)))]
        (is (:ok v) (pr-str v))
        (is (= (mapv first laws) (:kernel-checked v))))))
  (testing "direct define-modelled! on a recursive fn with :fn-params"
    (kl/ensure-session!)
    (let [fc (b/fn-codec ['Nat] [(b/codec 'Nat)] 'Bool (b/codec 'Bool))
          lc (b/codec '(List Nat))]
      (b/define-modelled! 'drive.rec_all '[p :- (=> Nat Bool) xs :- (List Nat)] 'Bool
                          '(fn go [p xs] (if (seq xs) (and (p (first xs)) (go p (next xs))) true))
                          KD {:codecs [fc lc]})
      (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! 'drive.rec_all [])))))))

;; ── Refusals on invalid recursive HOF calls ────────────────────────────────────────────

(defn- translate-refusal
  ([form] (translate-refusal form nil))
  ([form opts]
   (try
     (binding [callees/*find-source* sources/find-source]
       (tr/translate form KD nil opts))
     nil
     (catch clojure.lang.ExceptionInfo ex
       (select-keys (ex-data ex) [:kind :reason])))))

(deftest invalid-recursive-hof-calls-are-refused
  (is (= {:kind :clj/refused :reason :recursion}
         (translate-refusal '(fn [x] (writ.spec-demo.kernel-drive/bad-recur 2 inc x))))
      "recur changing a function argument is refused")
  (is (= {:kind :clj/refused :reason :recursion}
         (translate-refusal '(fn [x] (writ.spec-demo.kernel-drive/bad-self 2 inc x))))
      "self-call changing a function argument is refused")
  (is (= {:kind :clj/refused :reason :recursion}
         (translate-refusal '(fn [x] (writ.spec-demo.kernel-drive/bad-shadow 2 inc x))))
      "shadowing a fn param before recur is refused")
  (is (= {:kind :clj/refused :reason :escaping-fn}
         (translate-refusal '(fn [x] (writ.spec-demo.kernel-drive/bad-rest x inc))))
      "fn argument in variadic rest is refused")
  (is (= {:kind :clj/refused :reason :escaping-fn}
         (translate-refusal '(fn [x & xs] x) {:arity 3 :fn-params {2 1}}))
      "fn argument in second variadic position is refused structurally before indexing binders")
  (is (= {:kind :clj/refused :reason :escaping-fn}
         (translate-refusal '(fn [x] (writ.spec-demo.kernel-drive/bad-rest x :a inc))))
      "callee call with fn argument in second variadic position is refused")
  (is (= {:kind :clj/refused :reason :recursion}
         (translate-refusal '(fn [x]
                               (writ.spec-demo.kernel-drive/apply-n
                                2 (fn [y] (writ.spec-demo.kernel-drive/apply-n 1 inc y)) x))))
      "callback re-entering the same recursive callee is refused")
  (is (= {:kind :clj/refused :reason :side-effect}
         (translate-refusal '(fn [x] (pr-str x))))
      "direct user-code clojure.core/pr-str stays refused")
  (is (= {:kind :clj/refused :reason :side-effect}
         (translate-refusal '(fn [x] (clojure.core/pr-str x))))
      "qualified clojure.core/pr-str stays refused"))

;; ── Step-1000 boundary (completion at 1000 and step-limit error with 1000 ordered reqs) ─

(deftest drive-step-1000-boundary-checks-through-the-kernel
  (let [expected-reqs (vec (range 1000))]
    (testing "Jolt runtime agrees on step-1000 completion and step-limit error"
      (is (= {:result :finished :requests expected-reqs}
             (values/drive [:Do 0 1] writ.spec-demo.kernel-drive/step-1000 (fn [_] :ok))))
      (is (= {:error "the core did not finish in 1000 steps" :requests expected-reqs}
             (values/drive [:Do 0 1] writ.spec-demo.kernel-drive/count-spin-step (fn [_] :ok)))))
    (testing "kernel model evaluates completion at step 1000 and step-limit error with 1000 ordered requests"
      (kl/ensure-session!)
      (let [eval-drive (fn [form]
                         (let [res (binding [callees/*find-source* sources/find-source]
                                     (tr/translate form KD nil))]
                           (m/evaluate (:body res))))]
        (is (= {:some {:result :finished :requests expected-reqs}}
               (eval-drive '(fn [] (writ.spec.values/drive [:Do 0 1]
                                                           writ.spec-demo.kernel-drive/step-1000
                                                           (fn [_] :ok))))))
        (is (= {:some {:error "the core did not finish in 1000 steps" :requests expected-reqs}}
               (eval-drive '(fn [] (writ.spec.values/drive [:Do 0 1]
                                                           writ.spec-demo.kernel-drive/count-spin-step
                                                           (fn [_] :ok))))))))))

;; ── Cross-namespace same-name mutual recursion (Var identity, no bare-name shadowing) ──

(defn- setup-cross-ns-fixtures! []
  (let [ns-a 'writ.spec-demo.cross-a
        ns-b 'writ.spec-demo.cross-b]
    (create-ns ns-a)
    (create-ns ns-b)
    (binding [*ns* (the-ns ns-a)]
      (refer 'clojure.core)
      (eval '(declare go mstep)))
    (binding [*ns* (the-ns ns-b)]
      (refer 'clojure.core)
      (eval '(defn step [n f x]
               (if (zero? n)
                 x
                 (writ.spec-demo.cross-a/go (dec n) f (f x)))))
      (eval '(defn mstep [n f x]
               (if (zero? n)
                 (+ x 100)
                 (writ.spec-demo.cross-a/mstep (dec n) f (+ (f x) 2))))))
    (binding [*ns* (the-ns ns-a)]
      (eval '(defn step [n f x] (+ x 1000)))
      (eval '(defn go [n f x]
               (if (zero? n)
                 (step n f x)
                 (writ.spec-demo.cross-b/step (dec n) f (f x)))))
      (eval '(defn mstep [n f x]
               (if (zero? n)
                 (+ x 10)
                 (writ.spec-demo.cross-b/mstep (dec n) f (f x))))))
    (callees/register-source! ns-b 'step
                              '(fn step [n f x]
                                 (if (zero? n)
                                   x
                                   (writ.spec-demo.cross-a/go (dec n) f (f x)))))
    (callees/register-source! ns-b 'mstep
                              '(fn mstep [n f x]
                                 (if (zero? n)
                                   (+ x 100)
                                   (writ.spec-demo.cross-a/mstep (dec n) f (+ (f x) 2)))))
    (callees/register-source! ns-a 'step '(fn step [n f x] (+ x 1000)))
    (callees/register-source! ns-a 'go
                              '(fn go [n f x]
                                 (if (zero? n)
                                   (step n f x)
                                   (writ.spec-demo.cross-b/step (dec n) f (f x)))))
    (callees/register-source! ns-a 'mstep
                              '(fn mstep [n f x]
                                 (if (zero? n)
                                   (+ x 10)
                                   (writ.spec-demo.cross-b/mstep (dec n) f (f x)))))))

(deftest cross-namespace-same-name-mutual-recursion-resolves-by-var
  (setup-cross-ns-fixtures!)
  (is (= 1007 ((resolve 'writ.spec-demo.cross-a/go) 2 inc 5)))
  (is (= 14 ((resolve 'writ.spec-demo.cross-a/mstep) 2 inc 0)))
  (is (= 101 ((resolve 'writ.spec-demo.cross-a/mstep) 1 inc 0)))
  (let [pos [['cross-no-shadow
              '(forall [x Nat]
                 (= 1007 (writ.spec-demo.cross-a/go 2 inc 5)))]
             ['cross-same-name-even
              '(forall [x Nat]
                 (= 14 (writ.spec-demo.cross-a/mstep 2 inc 0)))]
             ['cross-same-name-odd
              '(forall [x Nat]
                 (= 101 (writ.spec-demo.cross-a/mstep 1 inc 0)))]]
        {:keys [by]} (check-batch pos)]
    (doseq [[nm _] pos]
      (assert-checked-std! (get by nm) (str nm))))
  (let [neg [['cross-shadow-false-twin
              '(forall [x Nat]
                 (= 7 (writ.spec-demo.cross-a/go 2 inc 5)))]
             ['cross-same-name-false-twin
              '(forall [x Nat]
                 (= 104 (writ.spec-demo.cross-a/mstep 2 inc 0)))]]
        {:keys [by]} (check-batch neg)]
    (doseq [[nm _] neg]
      (assert-script-failed! (get by nm) (str nm)))))

;; ── False-twin negative laws (MUST be refused by the kernel) ───────────────────────────

(deftest false-twin-laws-are-refused-by-the-kernel
  (let [laws [['wrong-result
               '(forall [s String q Nat c String a Nat]
                  (= [:Paid (inc a)]
                     (:result (writ.spec/drive (writ.spec-demo.vend/start s q c a)
                                               writ.spec-demo.vend/step
                                               (fn [_] :ok)))))]
              ['wrong-requests
               '(forall [s String q Nat c String a Nat]
                  (= [[:Reserve s q]]
                     (:requests (writ.spec/drive (writ.spec-demo.vend/start s q c a)
                                                 writ.spec-demo.vend/step
                                                 (fn [_] :ok)))))]
              ['wrong-requests-swapped
               '(forall [s String q Nat c String a Nat]
                  (= [[:Charge c a] [:Reserve s q]]
                     (:requests (writ.spec/drive (writ.spec-demo.vend/start s q c a)
                                                 writ.spec-demo.vend/step
                                                 (fn [_] :ok)))))]
              ['wrong-error-str-not-pr-str
               '(forall [x Nat]
                  (= {:error "a step is [:Do request state] or [:Done result], had bad"
                      :requests []}
                     (writ.spec.values/drive "bad" writ.spec-demo.vend/step (fn [_] x))))]
              ['wrong-result-on-malformed
               '(forall [x Nat]
                  (= :req (:result (writ.spec.values/drive [:Do :req] writ.spec-demo.vend/step (fn [_] x)))))]
              ['unclaimed-map-error
               '(forall [x Nat]
                  (string? (:error (writ.spec.values/drive {:not :a-step} writ.spec-demo.vend/step (fn [_] x)))))]
              ['spin-claims-result
               '(forall [x Nat]
                  (= x (:result (writ.spec.values/drive [:Do :tick 0]
                                                        writ.spec-demo.kernel-drive/spin-step
                                                        (fn [_] :ok)))))]
              ['wrong-apply-n
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 2) (writ.spec-demo.kernel-drive/apply-n 3 inc x))))]
              ['wrong-all-match
               '(forall [p (-> Nat Bool) xs (List Nat)]
                  (writ.spec-demo.kernel-drive/all-match? p xs))]
              ['wrong-ping
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 3) (writ.spec-demo.kernel-drive/ping 4 inc x))))]
              ['wrong-alt-n
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 4) (writ.spec-demo.kernel-drive/alt-n 3 (fn [v] (+ v 2)) (fn [v] (+ v 1)) x))))]
              ['wrong-variadic-recur-double-pack
               '(forall [x Nat]
                  (= 1 (writ.spec-demo.kernel-drive/drop-rest-apply identity 1 :a :b :c)))]
              ['wrong-fixed-vs-variadic
               '(forall [x Nat]
                  (= 32 (writ.spec-demo.kernel-drive/fixed-vs-variadic inc 10 20)))]
              ['wrong-hof-to-val-arity
               '(forall [x Int]
                  (=> (<= -1000 x 1000)
                      (= (+ x 2) (writ.spec-demo.kernel-drive/hof-to-val-arity 2 inc x))))]]
        {:keys [by]} (let [rows (mapv (fn [[nm prop]] {:law nm :status :tested :prop prop}) laws)
                           {:keys [results]} (kl/check-laws KD rows {} {:max-heartbeats 2000000})]
                       {:by (into {} (map (juxt :law :kernel)) results)})]
    (doseq [[nm _] laws]
      (if (contains? '#{spin-claims-result
                        wrong-variadic-recur-double-pack
                        wrong-fixed-vs-variadic
                        wrong-hof-to-val-arity}
                     nm)
        (assert-script-failed! (get by nm) (str nm))
        (assert-refused! (get by nm) (str nm))))))
