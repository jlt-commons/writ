(ns writ.lean.clj-model-rec-test
  "Recursion (self-calls, loop/recur, letfn, mutually recursive defmodel functions) as
   fuel-indexed models, and the refusal of a call of a function with no source.
   The kernel evaluates each model; the defmodel functions themselves run on Jolt, and the two
   must agree. Ansatz's Value-typed models (leaf-sum, widths, sq-down) are translated with
   define-model! and compared on EDN, since writ has no Value boundary type.

  Ported from Ansatz's test/ansatz/clj_model_rec_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.set]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :as callees :refer [defmodel]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.recursion-dep :as rdep]
            [writ.lean.clj-model.recursion-gen :as rgen]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.expr :as e]
            [writ.lean.level :as lvl]
            [writ.lean.clj-model-support :as s :refer [proves?]]
            [writ.spec-demo.kernel-rec-lit]
            [writ.spec-demo.loop-arms]
            [writ.spec-demo.loop-states]
            [writ.spec-demo.nat-chain]))

;; loop/recur over a vector
(defmodel sum-loop [xs]
  (loop [s (seq xs) acc 0]
    (if s (recur (next s) (+ acc (first s))) acc)))

;; self-recursion over nested maps and vectors (an EDN tree)
(defmodel leaf-sum [t]
  (cond (map? t) (reduce + 0 (map leaf-sum (vals t)))
        (vector? t) (reduce + 0 (map leaf-sum t))
        (int? t) t
        :else 0))

;; mutual recursion between two defmodel functions
(declare od?)
(defmodel ev? [n] (if (zero? n) true (od? (dec n))))
(defmodel od? [n] (if (zero? n) false (ev? (dec n))))

;; multi-arity, calling its own other arity
(defmodel cnt
  ([xs] (cnt xs 0))
  ([xs acc] (if (seq xs) (recur (next xs) (inc acc)) acc)))

;; recursion that conforms at its declared types
(defmodel has-zero? [xs] (loop [s (seq xs)] (cond (nil? s) false (= 0 (first s)) true :else (recur (next s)))))
(declare od-len?)
(defmodel ev-len? [xs] (if (seq xs) (od-len? (next xs)) true))
(defmodel od-len? [xs] (if (seq xs) (ev-len? (next xs)) false))
(defmodel lastv ([xs] (lastv xs 0)) ([xs acc] (if (seq xs) (recur (next xs) (first xs)) acc)))
(defmodel all-pos? [xs] (if (seq xs) (and (pos? (first xs)) (all-pos? (next xs))) true))

;; a modelled function calling a Clojure function whose source the model is not given
(defn ext-width
  "Not a defmodel: a call of it is refused."
  [m] (count (str m)))

(defmodel widths [m] (+ 1 (ext-width m)))

;; a modelled function passed to a higher-order function
(defmodel sq [x] (* x x))
(defmodel sum-sq [xs] (reduce + 0 (map sq xs)))

;; the default fuel cuts this one short (its argument grows), a user :fuel does not
(defmodel sq-down [x] (cond (neg? x) (sq-down (* x x)) (zero? x) :done :else (sq-down (dec x))))
(defmodel ^{:fuel (+ (* x x) 2)} sq-down-fueled [x]
  (cond (neg? x) (sq-down-fueled (* x x)) (zero? x) :done :else (sq-down-fueled (dec x))))

;; Nat counters and accumulator-carrying recursive functions (issue #219)
(defmodel step2 [n] (if (>= n 2) (step2 (- n 2)) n))
(defmodel bad-down [n] (if (>= n 0) (bad-down (dec n)) n))
(defmodel down-acc [n acc] (if (pos? n) (down-acc (dec n) (inc acc)) acc))
(defmodel dec-to [xs acc] (if (seq xs) (dec-to (next xs) (dec acc)) acc))
(defmodel bounce [xs acc]
  (if (seq xs)
    (if (pos? (first xs))
      (bounce (next xs) (inc acc))
      (bounce (next xs) (if (pos? acc) (dec acc) 0)))
    acc))
(defmodel two-acc [xs a b]
  (if (seq xs) (two-acc (next xs) (inc a) (dec b)) (- a b)))
(defmodel latch [xs flag]
  (if (seq xs) (latch (next xs) 1) flag))
(defmodel down2-acc [n acc]
  (if (>= n 2) (recur (- n 2) (inc acc)) acc))
(defmodel down2-plus-big [n acc]
  (if (>= n 2) (recur (- n 2) (inc acc)) (+ 50000000000000000000N acc)))

(def ^:private this-ns 'writ.lean.clj-model-rec-test)

(def ^:private capped-src '(fn [xs] (loop ^{:fuel 3} [s (seq xs) n 0] (if s (recur (next s) (inc n)) n))))

(defn- define-models! []
  (doseq [[f params ret src] [['sum-sq-of '[xs :- (List Int)] 'Int 'sum-sq]
                              ['capped '[xs :- (List Int)] 'Nat capped-src]
                              ['sum-of '[xs :- (List Int)] 'Int 'sum-loop]
                              ['even-nat '[n :- Nat] 'Bool 'ev?]
                              ['count-of '[xs :- (List Int)] 'Nat 'cnt]
                              ['has-zero-of '[xs :- (List Int)] 'Bool 'has-zero?]
                              ['ev-len-of '[xs :- (List Int)] 'Bool 'ev-len?]
                              ['last-of '[xs :- (List Int)] 'Int 'lastv]
                              ['all-pos-of '[xs :- (List Int)] 'Bool 'all-pos?]]]
    (b/define-modelled! f params ret src this-ns))
  (doseq [[k src] [["rec.leaves" 'leaf-sum] ["rec.sqd" 'sq-down] ["rec.sqd-fueled" 'sq-down-fueled]]]
    (s/define-model! k src this-ns)))

(use-fixtures :once (fn [f] (s/setup (fn [] (define-models!) (f)))))

(def ^:private int-lists [[] [1 2 3] [0] [5 0 7] [-1 2] [Long/MAX_VALUE 1] [3 3 3 3]])

(defn- faithful?
  "Does the model of `f` agree with the Jolt function `clj-f` on `inputs` (one argument each)?"
  [f clj-f inputs]
  (s/faithful? (s/check-model f clj-f (map vector inputs))))

(deftest loop-recur
  (is (= 6 (sum-loop [1 2 3])))
  (is (proves? '(= Int (sum-of (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 6) '[(rfl)])
      "the kernel evaluates the fuel-indexed model")
  (is (faithful? 'sum-of sum-loop int-lists)))

(deftest tree-walk
  (is (= 10 (leaf-sum {:a 1 :b [2 {:c 3}] :d 4})))
  (is (= {:some 10} (m/evaluate (list 'rec.leaves (m/encode {:a 1 :b [2 {:c 3}] :d 4})))))
  (is (s/faithful? (s/faithfulness "rec.leaves" {:clj-model/fixed 1} leaf-sum
                                   (map vector [{:a 1 :b [2 {:c 3}] :d 4} [1 [2 3]] 7 nil {:a "x"} [[[]]]])))))

(deftest mutual-recursion
  (testing "two defmodel functions form one group"
    (is (true? (ev? 10)))
    (is (proves? '(= Bool (even-nat 7) false) '[(rfl)]))
    (is (faithful? 'even-nat ev? [0 1 7 10 21]))))

(deftest multi-arity
  (is (= 3 (cnt [5 6 7])))
  (is (proves? '(= Nat (count-of (List.cons 5 (List.cons 6 List.nil))) 2) '[(rfl)]))
  (is (faithful? 'count-of cnt int-lists)))

(deftest a-call-of-a-fn-with-no-source-is-refused
  (testing "no opaque axiom stands in for code the model does not read"
    (is (= :no-source (:reason (try (b/define-modelled! 'width-of '[m :- Int] 'Int 'widths this-ns) nil
                                    (catch clojure.lang.ExceptionInfo ex (ex-data ex))))))
    (is (nil? (s/lookup "width-of")))))

(deftest modelled-callee-as-a-function-argument
  (is (= 14 (sum-sq [1 2 3])))
  (is (proves? '(= Int (sum-sq-of (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 14) '[(rfl)]))
  (is (faithful? 'sum-sq-of sum-sq int-lists)))

(deftest fuel
  (testing "out of fuel is no claim"
    (is (= {:some :done} (m/evaluate (list 'rec.sqd (m/encode 2)))) "counting down: within the default fuel")
    (is (nil? (m/evaluate (list 'rec.sqd (m/encode -5)))) "25 levels from a weight of 7: cut short")
    (is (= :done (sq-down -5)) "Jolt runs it to the end")
    (is (= {:some :done} (m/evaluate (list 'rec.sqd-fueled (m/encode -5)))) "^{:fuel (+ (* x x) 2)}"))
  (testing "a loop's :fuel"
    (is (proves? '(= Nat (capped (List.cons 1 (List.cons 2 List.nil))) 2) '[(rfl)]))
    (is (proves? '(= Nat (capped (List.cons 1 (List.cons 2 (List.cons 3 List.nil)))) 0) '[(rfl)])
        "3 levels: a list of 3 needs 4")
    (is (faithful? 'capped (eval capped-src) int-lists) "no claim is never a model bug")))

(deftest recursive-conformance
  (testing "recursion that conforms is proved by the default script (writ.lean.clj-model.recursion)"
    (doseq [[f clj-f] [['has-zero-of has-zero?] ['ev-len-of ev-len?] ['last-of lastv] ['all-pos-of all-pos?]]]
      (binding [a/*verbose* false] (b/prove-conforms! f []))
      (is (= :proved (b/status f)) (str f))
      (is (not-any? #{"sorryAx"} (a/collect-axioms (str f ".spec"))) (str f))
      (let [{:keys [counts]} (s/check-model f clj-f (map vector int-lists))]
        (is (= (count int-lists) (:agree counts)) (str f " agrees with Jolt everywhere")))))
  (testing "the generic adequacy lemma, once per arity"
    (is (some? (s/lookup "CljM.fix1.induct")))
    (is (some? (s/lookup "CljM.fix2.induct"))))
  (testing "recursion the templates do not argue stays :tested"
    ;; both conform, but a template holds neither the entry's branch condition (even-nat calls
    ;; od? with n - 1 where n is not 0) nor the member it is for (count-of's one-argument
    ;; arity pads its arguments with nil, which the other arity cannot increment)
    (doseq [f '[even-nat count-of]]
      (is (thrown? Throwable (binding [a/*verbose* false] (b/prove-conforms! f []))) (str f))
      (is (= :tested (b/status f)) (str f)))))

(deftest refusals
  (doseq [[form reason] '[[(fn [x] (vdsl x)) :unmodelled-fn]
                          [(fn [x] (clojure.set/union x x)) :unmodelled-fn]
                          [(fn f [a b c d e g h i j] (f a b c d e g h i j)) :recursion]]]
    (is (= reason (:reason (try (tr/translate form this-ns nil) nil
                                (catch clojure.lang.ExceptionInfo ex (ex-data ex)))))
        (pr-str form))))

;; ── Issue #219: Nat counters & accumulator generalisation ───────────────────────────────

(def ^:private RL 'writ.spec-demo.kernel-rec-lit)
(defn- rl [s] (symbol (str RL) (str s)))

(defn- check-rl [prop]
  (kl/check-law RL 'law prop {} {}))

(defn- assert-proves-modelled! [nm params ret form]
  (binding [callees/*find-source* kl/find-source]
    (b/define-modelled! nm params ret form this-ns))
  (binding [a/*verbose* false] (b/prove-conforms! nm []))
  (is (= :proved (b/status nm)) (str nm " should be :proved"))
  (is (not-any? #{"sorryAx"} (a/collect-axioms (str nm ".spec")))
      (str nm ".spec must not depend on sorryAx")))

(defn- proof-refusal-exception? [ex]
  (let [d (ex-data ex)
        msg (or (ex-message ex) "")]
    (boolean
     (and (not (:limit d))
          (or (= :clj-model/recursion-unproved (:kind d))
              (and (contains? d :ps)
                   (nil? (:kind d))
                   (str/starts-with? msg "Proof incomplete")))))))

(defn- assert-refuses-modelled! [nm params ret form msg]
  (binding [callees/*find-source* kl/find-source]
    (b/define-modelled! nm params ret form this-ns))
  (let [refused? (try
                   (binding [a/*verbose* false] (b/prove-conforms! nm []))
                   false
                   (catch clojure.lang.ExceptionInfo ex
                     (if (proof-refusal-exception? ex)
                       true
                       (throw ex))))]
    (is (true? refused?) msg)
    (is (= :tested (b/status nm)) msg)))

(deftest nat-counter-recursion
  (testing "Nat counter as recursive argument proves via Int.ofNat/Nat.cast matching (#219)"
    (is (= :checked (:kernel (check-rl (list 'forall '[x Int, n Nat]
                                             (list '= (list (rl 'keep-first) 'x 'n) 'x))))))
    (is (= :checked (:kernel (check-rl (list 'forall '[n Nat]
                                             (list '= (list (rl 'down) 'n) 0))))))
    (assert-proves-modelled! 'keep-first-same '[n :- Nat] 'Bool
                             '(fn [n] (if (= (writ.spec-demo.kernel-rec-lit/keep-first n n) n) true (throw (ex-info "fail" {})))))
    (assert-proves-modelled! 'step2-nat '[n :- Nat] 'Nat 'step2)
    (assert-proves-modelled! 'step2-lt2 '[n :- Nat] 'Bool
                             '(fn [n] (if (< (step2 n) 2) true (throw (ex-info "fail" {})))))
    (assert-proves-modelled! 'down-acc-nat '[n :- Nat] 'Nat '(fn [n] (down-acc n 0)))
    (assert-proves-modelled! 'down-acc-eq '[n :- Nat] 'Bool
                             '(fn [n] (if (= (down-acc n 0) n) true (throw (ex-info "fail" {}))))))
  (testing "false twins over Nat/Int counters MUST NOT prove"
    (is (= :not-checked (:kernel (check-rl (list 'forall '[n Int]
                                                 (list '= (list (rl 'down) 'n) 0)))))
        "down on negative Int returns n, not 0")
    (assert-refuses-modelled! 'bad-down-nat '[n :- Nat] 'Bool
                              '(fn [n] (if (= (bad-down n) 0) true (throw (ex-info "fail" {}))))
                              "bad-down decrements past 0 at n=0")
    (assert-refuses-modelled! 'step2-lt1-false '[n :- Nat] 'Bool
                              '(fn [n] (if (< (step2 n) 1) true (throw (ex-info "fail" {}))))
                              "step2 1 returns 1, not < 1")))

(deftest accumulator-generalisation
  (testing "literal and context accumulators generalise with sound inductive invariants (#219)"
    ;; exact issue #219 example through check-law (all 4 List representations)
    (is (= :checked (:kernel (check-rl (list 'forall '[xs (List Int)]
                                             (list '<= 0 (list (rl 'cnt-to) 'xs 0)))))))
    ;; non-zero lower bound, ctx-var lower bound, upper bound, unguarded, non-monotonic, multi-acc
    (assert-proves-modelled! 'cnt-to-ge5 '[xs :- (List Int)] 'Bool
                             '(fn [xs] (if (<= 5 (writ.spec-demo.kernel-rec-lit/cnt-to xs 5)) true (throw (ex-info "fail" {})))))
    (assert-proves-modelled! 'cnt-to-ge-acc '[xs :- (List Int), acc :- Int] 'Bool
                             '(fn [xs acc] (if (<= acc (writ.spec-demo.kernel-rec-lit/cnt-to xs acc)) true (throw (ex-info "fail" {})))))
    (assert-proves-modelled! 'dec-to-le0 '[xs :- (List Int)] 'Bool
                             '(fn [xs] (if (<= (dec-to xs 0) 0) true (throw (ex-info "fail" {})))))
    (assert-proves-modelled! 'tot-nat-ge0 '[xs :- (List Nat)] 'Nat
                             '(fn [xs] (writ.spec-demo.kernel-rec-lit/tot xs 0)))
    (assert-proves-modelled! 'sum-of-conforms '[xs :- (List Int)] 'Int 'sum-loop)
    (assert-proves-modelled! 'bounce-ge0 '[xs :- (List Int)] 'Nat '(fn [xs] (bounce xs 0)))
    (assert-proves-modelled! 'two-acc-ge0 '[xs :- (List Int)] 'Bool
                             '(fn [xs] (if (<= 0 (two-acc xs 0 0)) true (throw (ex-info "fail" {})))))
    ;; conservation invariants: cnt-to xs 0 = count xs, cnt-to xs acc = acc + count xs
    (assert-proves-modelled! 'cnt-to-eq-count '[xs :- (List Int)] 'Bool
                             '(fn [xs] (if (= (writ.spec-demo.kernel-rec-lit/cnt-to xs 0) (count xs)) true (throw (ex-info "fail" {})))))
    (assert-proves-modelled! 'cnt-to-acc-eq '[xs :- (List Int), acc :- Int] 'Bool
                             '(fn [xs acc] (if (= (writ.spec-demo.kernel-rec-lit/cnt-to xs acc) (+ acc (count xs))) true (throw (ex-info "fail" {}))))))
  (testing "finite scalar transition (0 -> 1 -> 1) falls back to exact templates when generalised plans fail"
    (assert-proves-modelled! 'latch-01 '[xs :- (List Int)] 'Bool
                             '(fn [xs] (let [r (latch xs 0)]
                                         (if (or (= r 0) (= r 1)) true (throw (ex-info "fail" {}))))))
    (assert-refuses-modelled! 'latch-always-0-false '[xs :- (List Int)] 'Bool
                              '(fn [xs] (if (= (latch xs 0) 0) true (throw (ex-info "fail" {}))))
                              "false on non-empty list: (latch [1] 0) = 1"))
  (testing "pair relation aggregation is branch-order independent and drops inconsistent relations"
    (let [sum-branch {:probe {:vlong {0 {:nondec? true} 1 {:noninc? true}}
                              :pair-rel {[0 1] #{:sum}}}}
          diff-branch {:probe {:vlong {0 {:nondec? true} 1 {:nondec? true}}
                               :pair-rel {[0 1] #{:diff}}}}
          break-branch {:probe {:vlong {0 {:nondec? true}} :pair-rel {}}}
          noop-branch {:probe {:vlong {} :pair-rel {}}}]
      (is (= [] (rgen/consistent-pair-rels [sum-branch diff-branch])))
      (is (= [] (rgen/consistent-pair-rels [diff-branch sum-branch])))
      (is (= [] (rgen/consistent-pair-rels [sum-branch break-branch])))
      (is (= [] (rgen/consistent-pair-rels [break-branch sum-branch])))
      (is (= [[[0 1] :sum]] (rgen/consistent-pair-rels [sum-branch sum-branch])))
      (is (= [[[0 1] :sum]] (rgen/consistent-pair-rels [sum-branch noop-branch])))
      (is (= [[[0 1] :sum]] (rgen/consistent-pair-rels [noop-branch sum-branch])))))
  (testing "a law whose branches enter two groups applies each branch's own theorem"
    (assert-proves-modelled! 'two-groups '[xs :- (List Int), b :- Bool] 'Bool
                             '(fn [xs b] (if b
                                           (if (<= 0 (writ.spec-demo.kernel-rec-lit/cnt-to xs 0)) true (throw (ex-info "fail" {})))
                                           (has-zero? xs))))
    (assert-refuses-modelled! 'two-groups-false '[xs :- (List Int), b :- Bool] 'Bool
                              '(fn [xs b] (if b
                                            (if (<= 1 (writ.spec-demo.kernel-rec-lit/cnt-to xs 0)) true (throw (ex-info "fail" {})))
                                            (has-zero? xs)))
                              "false on the empty list when b"))
  (testing "false accumulator twins MUST NOT prove"
    (is (= :not-checked (:kernel (check-rl (list 'forall '[xs (List Int)]
                                                 (list '<= 1 (list (rl 'cnt-to) 'xs 0))))))
        "false on empty list: (cnt-to [] 0) = 0 < 1")
    (is (= :not-checked (:kernel (check-rl (list 'forall '[xs (List Int)]
                                                 (list '<= 0 (list (rl 'tot) 'xs 0))))))
        "false on list with negative ints")
    (assert-refuses-modelled! 'cnt-to-neg1-false '[xs :- (List Int)] 'Bool
                              '(fn [xs] (if (<= 0 (writ.spec-demo.kernel-rec-lit/cnt-to xs -1)) true (throw (ex-info "fail" {}))))
                              "false on empty list: -1 < 0")
    (assert-refuses-modelled! 'cnt-to-eq-inc-false '[xs :- (List Int)] 'Bool
                              '(fn [xs] (if (= (writ.spec-demo.kernel-rec-lit/cnt-to xs 0) (+ 1 (count xs))) true (throw (ex-info "fail" {}))))
                              "off-by-one conservation law is false")
    (assert-refuses-modelled! 'dec-to-ge0-false '[xs :- (List Int)] 'Bool
                              '(fn [xs] (if (<= 0 (dec-to xs 0)) true (throw (ex-info "fail" {}))))
                              "false on non-empty list: (dec-to [1] 0) = -1 < 0"))
  (testing "assert-refuses-modelled! rethrows unrelated tactic/crash errors instead of swallowing them"
    (doseq [ex [(ex-info "Tactic error: discrimination tree maxRecDepth exceeded"
                         {:kind :tactic-error :limit :max-rec-depth :max-rec-depth 512})
                (ex-info "Tactic error: unexpected failure" {:kind :tactic-error})
                (ex-info "failed to synthesize instance" {:ps {} :message "failed to synthesize instance"})]]
      (is (not (proof-refusal-exception? ex)) (ex-message ex))
      (is (identical?
           ex
           (try
             (with-redefs [b/define-modelled! (fn [& _] nil)
                           b/prove-conforms! (fn [& _] (throw ex))]
               (assert-refuses-modelled! 'synthetic-unrelated '[n :- Nat] 'Bool '(fn [n] true) "must rethrow"))
             nil
             (catch clojure.lang.ExceptionInfo caught caught)))
          (ex-message ex)))))

(deftest recursive-quot-laws-check-and-false-twins-are-refused
  (let [std-axioms #{"Classical.choice" "Quot.sound" "propext"}]
    (kl/ensure-session!)
    (testing "non-tail-recursive and tail-recursive quot demo laws check with Init axioms only"
      (doseq [[sp nm prop]
              [['writ.spec-demo.nat-chain-spec 'half-halves
                '(forall [n Nat] (= (writ.spec-demo.nat-chain/half n) (quot n 2)))]
               ['writ.spec-demo.nat-chain-spec 'half-by-two-halves
                '(forall [n Nat] (= (writ.spec-demo.nat-chain/half-by-two n) (quot n 2)))]
               ['writ.spec-demo.nat-chain-spec 'thirds-divides
                '(forall [n Nat] (= (writ.spec-demo.nat-chain/thirds n) (quot n 3)))]
               ['writ.spec-demo.loop-arms-spec 'pairs-halves
                '(forall [n Nat] (= (writ.spec-demo.loop-arms/pairs n) (quot (inc n) 2)))]
               ['writ.spec-demo.loop-states-spec 'busy-trips-halves
                '(forall [n Nat] (= (writ.spec-demo.loop-states/busy-trips n) (quot n 2)))]]]
        (let [r (kl/check-law sp nm prop {} {})]
          (is (= :checked (:kernel r)) (str nm ": " (pr-str r)))
          (is (every? std-axioms (:axioms r)) (str nm " axioms: " (pr-str (:axioms r)))))))
    (testing "false recursive quot twins are refused"
      (doseq [[sp nm prop]
              [['writ.spec-demo.nat-chain-spec 'trap-half-3
                '(forall [n Nat] (= (writ.spec-demo.nat-chain/half n) (quot n 3)))]
               ['writ.spec-demo.loop-arms-spec 'trap-pairs-bad
                '(forall [n Nat] (= (writ.spec-demo.loop-arms/pairs n) (quot n 2)))]
               ['writ.spec-demo.loop-states-spec 'trap-busy-bad
                '(forall [n Nat] (= (writ.spec-demo.loop-states/busy-trips n) (quot (inc n) 2)))]]]
        (let [r (kl/check-law sp nm prop {} {})]
          (is (= :not-checked (:kernel r)) (str nm ": " (pr-str r))))))))

(deftest guarded-non-tail-recursion-drops-dependent-context-cleanly
  (let [std-axioms #{"Classical.choice" "Quot.sound" "propext"}]
    (kl/ensure-session!)
    (testing "guarded non-tail recursion checks cleanly without unbound fvar errors"
      (let [r (kl/check-law 'writ.spec-demo.nat-chain-spec 'half-guarded-1000
                            '(forall [n Nat] (=> (< n 1000)
                                                 (= (writ.spec-demo.nat-chain/half n) (quot n 2))))
                            {} {})]
        (is (= :checked (:kernel r)) (pr-str r))
        (is (every? std-axioms (:axioms r)) (pr-str (:axioms r)))))
    (testing "guarded non-tail law false without its guard fails cleanly without unbound-fvar kernel errors"
      (let [r (kl/check-law 'writ.spec-demo.nat-chain-spec 'half-guarded-lt2
                            '(forall [n Nat] (=> (< n 2)
                                                 (= (writ.spec-demo.nat-chain/half n) 0)))
                            {} {})]
        (is (= :not-checked (:kernel r)) (pr-str r))
        (is (not= :kernel (:reason r)) (pr-str r))
        (is (not (str/includes? (str (:detail r)) "fvar")) (pr-str r)))
      (assert-refuses-modelled!
       'half-guarded-false-without-guard '[n :- Nat] 'Bool
       '(fn [n] (if (< n 2)
                  (if (= (writ.spec-demo.nat-chain/half n) 0) true (throw (ex-info "fail" {})))
                  true))
       "guarded non-tail law false without its guard must fail cleanly without an unbound-fvar exception"))
    (testing "dep-spec-info transitively drops context entries depending on nid and rejects dangling targets"
      (let [dep-spec-info #'rdep/dep-spec-info
            nid 101
            cid 102
            h1 103
            h2 104
            h3 105
            rid 106
            nfv (e/fvar nid)
            cfv (e/fvar cid)
            ctx [[nid "n" rgen/NatT]
                 [cid "c" rgen/IntT]
                 [h1 "h1" (e/app (rgen/c "P1") nfv)]
                 [h2 "h2" (e/app (rgen/c "P2") (e/fvar h1))]
                 [h3 "h3" (e/app (rgen/c "P3") cfv)]]
            mk-q (fn [target]
                   (e/app* (rgen/c "Option.bind") (e/fvar rid)
                           (e/lam "v" rgen/V
                                  (e/app* (rgen/c "CljM.eq") (e/bvar 0)
                                          (e/app (rgen/c "CljM.V.vlong") target))
                                  :default)))
            init-tm {:args [(e/app (rgen/c "CljM.V.vlong") (rgen/int-of-nat nfv))]}
            base-grp {:k 1 :F (rgen/c "F") :tag (e/lit-nat 0) :r-id rid :ctx ctx}
            ok (dep-spec-info (assoc base-grp :q-body (mk-q (rgen/int-add (rgen/int-of-nat nfv) cfv)))
                              [init-tm])
            bad-target (dep-spec-info (assoc base-grp :q-body (mk-q (e/app (rgen/c "G") (e/fvar h2))))
                                      [init-tm])
            bad-F (dep-spec-info (assoc base-grp :F (e/app (rgen/c "F") (e/fvar h1))
                                        :q-body (mk-q (rgen/int-of-nat nfv)))
                                 [init-tm])]
        (is (= [cid h3] (mapv first (:other-ctx ok))))
        (is (nil? bad-target))
        (is (nil? bad-F))))))

(deftest int-lit-and-quot-offset-handle-long-min-and-bigint
  (testing "int-lit and int-lit-val roundtrip Long/MIN_VALUE and BigInt literals without overflow"
    (let [neg-min (-' Long/MIN_VALUE)
          big-pos 100000000000000000000N
          big-neg -100000000000000000000N
          of-nat-big (e/app* (e/const' (rgen/nm "OfNat.ofNat") [lvl/zero])
                             rgen/IntT (e/lit-nat big-pos) (rgen/c "inst"))
          neg-expr (fn [inner]
                     (e/app* (e/const' (rgen/nm "Neg.neg") [lvl/zero])
                             rgen/IntT (rgen/c "Int.instNeg") inner))]
      (doseq [v [0 1 -1 Long/MAX_VALUE Long/MIN_VALUE neg-min big-pos big-neg]]
        (is (== v (rgen/int-lit-val (rgen/int-lit v))) (str "roundtrip " v)))
      (is (== big-pos (rgen/int-lit-val of-nat-big)))
      (is (== neg-min (rgen/int-lit-val (neg-expr (rgen/int-lit Long/MIN_VALUE)))))
      (is (== big-neg (rgen/int-lit-val (neg-expr (rgen/int-lit big-pos)))))))
  (testing "quotient offset synthesis handles Long/MIN_VALUE and BigInt offsets/divisors"
    (let [big-d 100000000000000000000N
          fresh (atom 9000)
          fresh-id #(swap! fresh inc)
          cnt-fv (e/fvar 1)
          acc-fv (e/fvar 2)
          mk-vlong #(e/app (rgen/c "CljM.V.vlong") %)
          qspec {:p-cnt 0 :p-acc 1 :c0 Long/MIN_VALUE :d big-d
                 :denom (rgen/int-lit big-d)
                 :rhs (e/app* (rgen/c "Int.tdiv") cnt-fv (rgen/int-lit big-d))
                 :e-acc rgen/int-zero}
          plan {:gen-from 0
                :scalar {0 {:ctor "CljM.V.vlong" :type rgen/IntT :guard-fn nil}
                         1 {:ctor "CljM.V.vlong" :type rgen/IntT :guard-fn nil}}
                :quot-rel qspec}
          root-tm (rgen/generalize-template fresh-id
                                            {:vars [[1 "n" rgen/IntT] [2 "a" rgen/IntT]]
                                             :args [(mk-vlong cnt-fv) (mk-vlong acc-fv)]
                                             :guards []}
                                            plan)
          step-tm {:vars [[1 "n" rgen/IntT] [2 "a" rgen/IntT]]
                   :args [(mk-vlong (rgen/int-sub cnt-fv (rgen/int-lit Long/MIN_VALUE)))
                          (mk-vlong (rgen/int-add acc-fv rgen/int-one))]
                   :guards []}
          child-tm (rgen/generalize-template fresh-id step-tm plan root-tm)]
      (is (== Long/MIN_VALUE (:quot-c root-tm)))
      (is (= 1 (count (:guards root-tm))))
      (is (== (-' Long/MIN_VALUE (-' Long/MIN_VALUE) big-d) (:quot-c child-tm)))
      (is (= 1 (count (:guards child-tm))))))
  (testing "recursive quot laws with BigInt offset and Long/MIN_VALUE do not overflow"
    (assert-proves-modelled!
     'down2-plus-big-quot '[n :- Nat] 'Bool
     '(fn [n] (if (= (down2-plus-big n 0) (quot (+ 100000000000000000000N n) 2)) true (throw (ex-info "fail" {})))))
    (let [r (kl/check-law 'writ.spec-demo.nat-chain-spec 'half-guarded-long-min
                          '(forall [n Nat] (=> (< -9223372036854775808 n)
                                               (= (writ.spec-demo.nat-chain/half n) (quot n 2))))
                          {} {})]
      (is (= :checked (:kernel r)) (pr-str r)))
    (assert-refuses-modelled!
     'down2-min-offset-false '[n :- Nat] 'Bool
     '(fn [n] (if (= (down2-acc n 0) (quot (+ n -9223372036854775808) 2)) true (throw (ex-info "fail" {}))))
     "Long/MIN_VALUE offset must fail cleanly as a proof refusal without overflowing")))
