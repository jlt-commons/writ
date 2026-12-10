(ns writ.lean.clj-model-rec-test
  "Recursion (self-calls, loop/recur, letfn, mutually recursive defmodel functions) as
   fuel-indexed models, calls into DSL functions, and opaque calls of unmodelled functions.
   The kernel evaluates each model; the defmodel functions themselves run on Jolt, and the two
   must agree. Ansatz's Value-typed models (leaf-sum, widths, sq-down) are translated with
   define-model! and compared on EDN, since writ has no Value boundary type.

  Ported from Ansatz's test/ansatz/clj_model_rec_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :refer [defmodel]]
            [writ.lean.clj-model.proof :as pf]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.clj-model-support :as s :refer [proves?]]
            [clojure.set]))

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

;; a modelled function calling a DSL function and an unmodelled Clojure function
(defn ext-width
  "Not a defmodel: calls of it are opaque."
  [m] (count (str m)))

(declare dbl vdsl)                      ;; a/defns, defined once the fixture has an env
(defmodel quad [x] (dbl (dbl x)))
(defmodel widths [m] (+ 1 (ext-width m)))

;; a modelled function passed to a higher-order function
(defmodel sq [x] (* x x))
(defmodel sum-sq [xs] (reduce + 0 (map sq xs)))

;; the default fuel cuts this one short (its argument grows), a user :fuel does not
(defmodel sq-down [x] (cond (neg? x) (sq-down (* x x)) (zero? x) :done :else (sq-down (dec x))))
(defmodel ^{:fuel (+ (* x x) 2)} sq-down-fueled [x]
  (cond (neg? x) (sq-down-fueled (* x x)) (zero? x) :done :else (sq-down-fueled (dec x))))

(def ^:private this-ns 'writ.lean.clj-model-rec-test)

(def ^:private capped-src '(fn [xs] (loop ^{:fuel 3} [s (seq xs) n 0] (if s (recur (next s) (inc n)) n))))

(defn- define-models! []
  (binding [*ns* (the-ns this-ns)]
    (eval '(writ.lean.core/defn dbl [x :- Int] Int (* 2 x)))
    (eval '(writ.lean.core/defn vdsl [v :- (List Int)] Int 0)))
  (doseq [[f params ret src] [['sum-sq-of '[xs :- (List Int)] 'Int 'sum-sq]
                              ['capped '[xs :- (List Int)] 'Nat capped-src]
                              ['sum-of '[xs :- (List Int)] 'Int 'sum-loop]
                              ['even-nat '[n :- Nat] 'Bool 'ev?]
                              ['count-of '[xs :- (List Int)] 'Nat 'cnt]
                              ['quad-of '[x :- Int] 'Int 'quad]
                              ['width-of '[m :- Int] 'Int 'widths]
                              ['has-zero-of '[xs :- (List Int)] 'Bool 'has-zero?]
                              ['ev-len-of '[xs :- (List Int)] 'Bool 'ev-len?]
                              ['last-of '[xs :- (List Int)] 'Int 'lastv]
                              ['all-pos-of '[xs :- (List Int)] 'Bool 'all-pos?]]]
    (b/define-modelled! f params ret src this-ns))
  (doseq [[k src] [["rec.leaves" 'leaf-sum] ["rec.sqd" 'sq-down] ["rec.sqd-fueled" 'sq-down-fueled]]]
    (b/define-model! k src this-ns)))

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

(deftest dsl-callee
  (is (proves? '(= Int (quad-of 3) 12) '[(rfl)]))
  (testing "on Jolt an a/defn Var holds its kernel name, so the run uses dbl's Clojure reading"
    (with-redefs [dbl (fn [x] (* 2 x))]
      (is (= 12 (quad 3)))
      (is (faithful? 'quad-of quad [0 3 -7 1000]))))
  (is (empty? (:opaque (b/info 'quad-of)))))

(deftest opaque-callee
  (is (= ["writ.lean.clj-model-rec-test/ext-width"] (:opaque (b/info 'width-of))))
  (is (= 2 (widths 7)))
  (is (= ["writ.lean.clj-model-rec-test/ext-width"] (:opaque (pf/trust-report 'width-of))))
  (testing "the kernel cannot evaluate through the axiom (Ansatz ran the real ext-width in the
            compiled model; writ has no compiled model): evaluation is stuck on it"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"did not reduce"
                          (m/evaluate (list 'width-of.clj (m/encode 7)))))
    (is (some #(re-find #"ext_width\.opaque" %) (a/collect-axioms "width-of"))
        "the opaque axiom is in the closure")))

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

(deftest conformance-proofs
  (testing "a model calling a DSL function: the default script unfolds the callee's model"
    (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! 'quad-of []))))
    (is (= :proved (b/status 'quad-of)))))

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
  (testing "recursion that does not conform at its declared types stays :tested"
    ;; even-nat: past Long/MAX_VALUE `dec` makes no claim; count-of: `inc` overflows on a
    ;; list of 2^63 elements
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
