(ns writ.lean.clj-model-test
  "The kernel model of plain Clojure (writ.lean.clj-model), its translator, the boundary codecs
   and define-modelled! (a Clojure function becomes a definition from its source). Where
   Ansatz ran the compiled model, writ's kernel evaluates it and the real function runs on
   Jolt. Left out with what they test: the runtime codec of compiled model values, the Value
   showcase and codegen (writ has neither a Value boundary type nor code generation).

  Ported from Ansatz's test/ansatz/clj_model_test.clj (Apache 2.0). See NOTICE."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.clj-model-support :as s :refer [proves? run-op]]))

(def ^:private this-ns 'writ.lean.clj-model-test)

(def ^:private clamp-src '(fn [x lo hi] (cond (< x lo) lo (> x hi) hi :else x)))

(defn- define-models! []
  (doseq [[f params ret src] [['clamp '[x :- Int, lo :- Int, hi :- Int] 'Int clamp-src]
                              ['id-nat '[x :- Int] 'Nat '(fn [x] x)]
                              ['id-int '[x :- Int] 'Int '(fn [x] x)]
                              ['id-bool '[x :- Bool] 'Bool '(fn [x] x)]
                              ['id-str '[x :- String] 'String '(fn [x] x)]
                              ['not-a-string '[x :- Int] 'String '(fn [x] (if (pos? x) "pos" x))]
                              ['succ-int '[x :- Int] 'Int '(fn [x] (if (neg? x) (throw (ex-info "neg" {})) (+ x 1)))]]]
    (b/define-modelled! f params ret src this-ns))
  (binding [*ns* (the-ns this-ns) a/*verbose* false]
    (eval '(writ.lean.core/defn use-succ [x :- Int] Int (succ-int x)))))

(use-fixtures :once (fn [f] (s/setup (fn [] (define-models!) (f)))))

;; ── The model ───────────────────────────────────────────────────────────────────────────

(deftest constructors-are-fixed
  (is (= 19 (count m/ctors)))
  (is (= '[vnil vbool vlong vdouble vchar vstr vkw vsym vcons ventry vlist vlseq vvec vmap vset vment vrec vumap vrep]
         (mapv first m/ctors))
      "append-only: every exhaustive match depends on this order")
  (is (= 19 (count (:ctors (s/lookup "CljM.V"))))))

(deftest ops-in-the-kernel
  (doseq [[k args expected]
          [["CljM.add" [1 2] 3] ["CljM.add" [Long/MAX_VALUE 1] 9223372036854775808N] ["CljM.add" [9223372036854775808N 1] 9223372036854775809N]
           ["CljM.add" [9223372036854775808N -1] Long/MAX_VALUE] ["CljM.add" [Long/MIN_VALUE -1] -9223372036854775809N]
           ["CljM.sub" [-1 Long/MIN_VALUE] Long/MAX_VALUE] ["CljM.sub" [5 Long/MIN_VALUE] 9223372036854775813N]
           ["CljM.sub" [5 3] 2] ["CljM.mul" [3 4] 12] ["CljM.mul" [Long/MAX_VALUE 2] 18446744073709551614N]
           ["CljM.neg" [Long/MIN_VALUE] 9223372036854775808N] ["CljM.inc" [Long/MAX_VALUE] 9223372036854775808N]
           ["CljM.dec" [Long/MIN_VALUE] -9223372036854775809N] ["CljM.lt" [Long/MAX_VALUE 9223372036854775808N] true]
           ["CljM.eq" [9223372036854775808N 9223372036854775808N] true] ["CljM.eq" [Long/MAX_VALUE 9223372036854775808N] false] ["CljM.inc" [1.5] 2.5] ["CljM.num" [nil] nil] ["CljM.num" ["a"] :none]
           ["CljM.lt" [1 2] true] ["CljM.lt" [1 2.0] :none] ["CljM.ge" [2 2] true] ["CljM.zeroQ" [-0.0] true]
           ["CljM.eq" [[1 2] '(1 2)] true] ["CljM.eq" [{:a 1 :b [1]} {:b '(1) :a 1}] true] ["CljM.eq" [1 1.0] false]
           ["CljM.eq" [nil ()] false] ["CljM.eq" [#{1 2} #{2 1}] true]
           ["CljM.get" [{:a 1} :a] 1] ["CljM.get3" [{:a nil} :a 5] nil] ["CljM.get3" [{} :a 5] 5]
           ["CljM.get" [[1 2 3] 1] 2] ["CljM.get" [[1 2 3] 4294967297] :none] ["CljM.get" [5 :a] nil]
           ["CljM.assoc" [{:a 1 :b 2} :a 3] {:a 3 :b 2}] ["CljM.assoc" [[1 2] 2 9] [1 2 9]] ["CljM.assoc" [[1 2] 3 9] :none]
           ["CljM.dissoc" [{:a 1 :b 2} :a] {:b 2}] ["CljM.count" [nil] 0] ["CljM.count" ["ab"] 2] ["CljM.count" ["😀"] :none]
           ["CljM.not" [0] false] ["CljM.not" [nil] true] ["CljM.intQ" [9223372036854775808N] false]
           ["CljM.disj1" [#{1 2} 1] #{2}] ["CljM.disj1" [#{1 2} 3] #{1 2}] ["CljM.disj1" [nil 1] nil]
           ["CljM.disj1" [#{[1] 2} '(1)] #{2}] ["CljM.disj1" [[1 2] 1] :none] ["CljM.disj1" [{:a 1} :a] :none]]]
    (is (m/strict= expected (apply run-op k args)) (str k " " (pr-str args))))
  (testing "a claim agrees with Jolt"
    (doseq [[k f args] [["CljM.add" + [1 2]] ["CljM.mul" * [3 4]] ["CljM.inc" inc [1.5]] ["CljM.eq" = [[1 2] '(1 2)]]
                        ["CljM.get" get [[1 2 3] 1]] ["CljM.assoc" assoc [{:a 1 :b 2} :a 3]] ["CljM.count" count ["ab"]]
                        ["CljM.disj1" disj [#{1 2 :a} :a]] ["CljM.disj1" disj [nil 1]]]]
      (is (m/agree? (apply m/evaluate-op k args) #(apply f args)) k))))

(deftest mod-rem-and-quot-agree-with-jolt
  (testing "mod takes the divisor's sign, rem the dividend's, quot rounds toward zero, exact past long range"
    (doseq [i [7 -7 0 1 -1 9 -9 6 -6 Long/MAX_VALUE Long/MIN_VALUE 9223372036854775808N -9223372036854775809N
               100000000000000000000N -100000000000000000001N]
            j [2 -2 3 -3 1 -1 7 Long/MAX_VALUE Long/MIN_VALUE 9223372036854775808N]
            [k f] [["CljM.mod" mod] ["CljM.rem" rem] ["CljM.quot" quot]]]
      (is (m/strict= (f i j) (run-op k i j)) (str k " " i " " j))))
  (testing "Jolt: Long/MIN_VALUE quot -1 is a BigInt, as the model's Int is"
    (is (= 9223372036854775808N (quot Long/MIN_VALUE -1)))
    (is (m/strict= 9223372036854775808N (run-op "CljM.quot" Long/MIN_VALUE -1))))
  (testing "quot and rem: (= a (+ (* b (quot a b)) (rem a b))) on the grid"
    (doseq [i [7 -7 0 Long/MIN_VALUE 9223372036854775808N] j [2 -2 3 -1 Long/MIN_VALUE]]
      (is (= i (+ (* j (run-op "CljM.quot" i j)) (run-op "CljM.rem" i j))) (str i " " j))))
  (testing "Jolt throws on a zero divisor and gives a double from a double"
    (is (thrown? Exception (quot 7 0)))
    (is (= 3.0 (quot 7.5 2))))
  (testing "a zero divisor and a double are no claim"
    (doseq [k ["CljM.mod" "CljM.rem" "CljM.quot"]]
      (is (= :none (run-op k 7 0)))
      (is (= :none (run-op k 7.5 2)))
      (is (= :none (run-op k 7 2.0)))
      (is (= :none (run-op k nil 2))))))

(deftest kernel-spot-checks
  (testing "the kernel proves the same answers by rfl"
    (is (proves? '(= (Option CljM.V) (CljM.add (CljM.V.vlong 2) (CljM.V.vlong 3)) (Option.some (CljM.V.vlong 5))) '[(rfl)]))
    (is (proves? '(= (Option CljM.V) (CljM.add (CljM.V.vlong 9223372036854775807) (CljM.V.vlong 1))
                     (Option.some (CljM.V.vlong 9223372036854775808))) '[(rfl)]))
    (is (proves? '(= (Option CljM.V) (CljM.sub (CljM.V.vlong -1) (CljM.V.vlong -9223372036854775808))
                     (Option.some (CljM.V.vlong 9223372036854775807))) '[(rfl)]))
    (is (proves? '(= Bool (CljM.truthy (CljM.V.vlist CljM.V.vnil)) true) '[(rfl)]))
    (is (proves? '(= (Option CljM.V) (CljM.get (CljM.V.vmap (CljM.V.ventry (CljM.V.vkw "a") (CljM.V.vlong 1) CljM.V.vnil))
                                               (CljM.V.vkw "a"))
                     (Option.some (CljM.V.vlong 1))) '[(rfl)]))))

(deftest encode-decode-round-trips
  (doseq [x [nil true 0 -1 Long/MIN_VALUE 9223372036854775808N 1.5 -0.0 \a "s" :a :ns/k 'sym () '(1 2) [1 [2]]
             {:a 1 :b {:c [nil]}} #{1 :a}]]
    (is (m/strict= x (:some (m/evaluate (list 'Option.some (m/encode x))))) (pr-str x)))
  (testing "strict= keeps what = forgets"
    (is (not (m/strict= [1] '(1))))
    (is (not (m/strict= 1 1.0)))
    (is (not (m/strict= 0.0 -0.0)))
    (is (m/strict= Double/NaN Double/NaN))
    (is (m/strict= 1 1N))
    (is (m/strict= {:a [1] :b 2} (hash-map :b 2 :a [1])))))

(deftest jolt-facts-the-model-relies-on
  ;; Ansatz settled these on Clojure 1.12.0; on Jolt some differ, and where they do the model's
  ;; answer is none (no claim), which stays sound
  (let [sub (fn [a b] (- a b))
        big (zipmap (range 9) (range 9))]
    (is (= Long/MAX_VALUE (sub -1 Long/MIN_VALUE))
        "Jolt: boxed - returns the exact difference (the JVM negates first and throws); so does the model")
    (is (= Long/MAX_VALUE (- -1 Long/MIN_VALUE)) "the primitive path agrees")
    (is (= 9223372036854775808N ((fn [x] (inc x)) Long/MAX_VALUE))
        "Jolt: boxed inc promotes (the JVM throws); so does the model")
    (is (= 18446744073709551614N (reduce + 0 [Long/MAX_VALUE Long/MAX_VALUE])) "through reduce")
    (is (= 9223372036854775809N (loop [i 9223372036854775806 n 0] (if (< n 3) (recur (inc i) (inc n)) i)))
        "a loop local initialised from a literal is boxed: it promotes")
    (is (instance? Long (- (+ Long/MAX_VALUE 1) 1)) "a result back in long range is a Long again")
    (is (= Long/MAX_VALUE (- (+ Long/MAX_VALUE 1) 1)) "and = across Long and BigInt")
    (is (thrown? Exception ((fn [^long x] (inc x)) Long/MAX_VALUE))
        "a primitive local throws: the translator refuses primitive hints")
    (is (not ((fn [x] (= x x)) Double/NaN)) "Jolt: a boxed NaN is not = itself (the JVM: identity); = on NaN is no claim")
    (is (instance? clojure.lang.PersistentHashMap (dissoc big 0)) "dissoc keeps a hash map a hash map")
    (is (list? (rest [1])) "(rest [1]) is () — an EmptyList, list?")
    (is (nil? (apply + [nil])) "(+ nil) is nil")
    (is (nil? (get "abc" :a)))
    (is (= 1 (count "😀")) "Jolt counts code points (the JVM: 2 UTF-16 units); the model makes no claim past the BMP")
    (is (= 1 (count (hash-map 0.0 :a -0.0 :z))) "Jolt's hash maps take 0.0 and -0.0 as one key; the model's key equality makes no claim on doubles")))

;; ── Translation ─────────────────────────────────────────────────────────────────────────

(deftest refusals
  (doseq [[form reason]
          '[[(fn [x] (keep-indexed vector x)) :higher-order] [(fn [x] (let [[a & b c] x] a)) :destructuring] [(fn [x] (let [a/b x] a)) :destructuring]
            [(fn [x] (println x) x) :multi-form-body]
            [(fn [x] (Math/abs x)) :interop] [(fn [x] (.length x)) :interop] [(fn [x] Long/MAX_VALUE) :interop]
            [(fn f [a b c d e g h i j] (f a b c d e g h i j)) :recursion] [(fn [x] (self x)) :recursion] [(fn [x] (interleave x x)) :unmodelled-fn]
            [(fn [x] (swap! x inc)) :mutable-state] [(fn [x] (try x (catch Exception e nil))) :try-catch]
            [(fn [x] (print-method x nil)) :dispatch] [(fn ([x] x) ([x y] y)) :multi-arity] [(fn [x] (re-find #"a" x)) :regex]
            [(fn [x] (iterate inc x)) :lazy-infinite] [(fn [x] (eval x)) :eval] [(fn [x] *out*) :dynamic-var]
            [(fn [x] inc) :escaping-fn] [(fn [x] (fn [y] y)) :escaping-fn] [(fn [x] (apply + x)) :higher-order]
            [(fn [x] [(partial + x)]) :escaping-fn] [(fn [x] (let [f (fn [y] y)] f)) :escaping-fn]
            [(fn [x] (into [] (mapcat inc) x)) :higher-order]
            [(fn [^long x] (inc x)) :primitive-hint] [(fn [x] (let [^long y x] (inc y))) :primitive-hint]
            [(fn ^long [x] (inc x)) :primitive-hint] [(fn [x] (loop [^long i x] (inc i))) :primitive-hint]
            [(fn [x] (map (fn [^double y] y) x)) :primitive-hint]]]
    (let [data (try (tr/translate form this-ns 'self) nil
                    (catch clojure.lang.ExceptionInfo ex (ex-data ex)))]
      (is (= :clj/refused (:kind data)) (pr-str form))
      (is (= reason (:reason data)) (pr-str form))
      (is (contains? tr/refusal-reasons (:reason data))))))

(deftest macros-expand-in-the-source-namespace
  (let [{:keys [body]} (tr/translate '(fn [a b] (when-some [x a] (cond-> x (pos? b) inc))) this-ns 'f)]
    (is (seq? body))
    (is (not-any? #{'when-some 'cond-> 'clojure.core/let} (flatten (seq body))))))

;; ── define-modelled! ────────────────────────────────────────────────────────────────────

(deftest clamp-is-a-definition-and-proves-conforming
  (let [ci (s/lookup "clamp")]
    (is (env/def? ci) "a modelled name is a definition, not an axiom")
    (is (= "irreducible" (get (env/get-extension (a/env) :reducibility-status {}) "clamp"))))
  (is (= :tested (b/status 'clamp)))
  (let [clamp (eval clamp-src)
        inputs (for [x [-5 0 1 2 3 5 Long/MIN_VALUE Long/MAX_VALUE] [lo hi] [[1 3] [0 0] [-10 10]]] [x lo hi])
        {:keys [counts]} (s/check-model 'clamp clamp inputs)]
    (is (= [3 1 2] [(clamp 5 1 3) (clamp -2 1 3) (clamp 2 1 3)]))
    (is (= (count inputs) (:agree counts)) "the kernel's model and Jolt agree on every input"))
  (binding [a/*verbose* false]
    (b/prove-conforms! 'clamp
                       '[(simp [clamp.clj CljM.encInt CljM.lt CljM.ltL CljM.gt CljM.truthy])
                         (split)
                         (all_goals (simp [CljM.decInt CljM.lt CljM.ltL CljM.truthy]))
                         (split)
                         (all_goals (rfl))]))
  (is (= :proved (b/status 'clamp)))
  (is (some? (s/lookup "clamp.conforms")))
  (is (some? (s/lookup "clamp.spec")) "f.spec from the generic lemma")
  (is (not-any? #{"sorryAx"} (a/collect-axioms "clamp.spec"))))

(deftest boundary-agrees-per-type
  (testing "Nat: dec requires 0 ≤ i"
    (is (proves? '(= Nat (id-nat 5) 5) '[(rfl)]))
    (is (proves? '(= Nat (id-nat -1) 0) '[(rfl)]) "the default where the model's result does not decode"))
  (testing "Int"
    (is (proves? '(= Int (id-int -7) -7) '[(rfl)])))
  (testing "Bool"
    (is (proves? '(= Bool (id-bool true) true) '[(rfl)])))
  (testing "String"
    (is (proves? '(= String (id-str "a😀") "a😀") '[(rfl)]))
    (is (proves? '(= String (not-a-string 1) "pos") '[(rfl)]))
    (is (proves? '(= String (not-a-string -1) "") '[(rfl)]))))

(deftest an-untranslatable-source-is-refused-at-definition
  (let [data (try (b/define-modelled! 'bad-model '[x :- Int] 'Int '(fn [x] (interleave x x)) this-ns) nil
                  (catch clojure.lang.ExceptionInfo ex (ex-data ex)))]
    (is (= :unmodelled-fn (:reason data)))))

(deftest a-dsl-caller-sees-the-tested-gap
  (testing "where the model says none, f is the default: the gap is visible to proofs"
    (is (proves? '(= Int (use-succ 4) 5) '[(rfl)]))
    (is (proves? '(= Int (succ-int 9223372036854775807) 9223372036854775808) '[(rfl)])
        "past long range the model promotes, as Jolt does")
    (is (proves? '(= Int (succ-int -1) 0) '[(rfl)]))
    (is (thrown? Throwable (binding [a/*verbose* false] (b/prove-conforms! 'succ-int [])))
        "succ-int does not conform: it throws on a negative")
    (is (= :tested (b/status 'succ-int)))))
