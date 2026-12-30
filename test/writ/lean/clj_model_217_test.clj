(ns writ.lean.clj-model-217-test
  "Positive and negative (false-twin) kernel soundness tests for writ#217 (writ-3pl.5.1.17):
   1. Structural induction over recursive `data` values (`data-ind`).
   2. Refinements carrying a `:build` generator fn (soundly quantified over Base ∧ pred).
   3. Core predicates and ops (`nat-int?`, `pos-int?`, `neg-int?`, `abs`, `==`, `compare`,
      `seqable?`, `peek`, `pop`, `butlast`, `clojure.string/trim`, `merge-with`, computed-key
      map literals, non-finite double/BigInt literals, `refine` `Name?` extraction).
   4. Assumed pure host members (`Math/sqrt`, `Math/abs`) as universally quantified fn params
      recorded in `:assumes`, while refusing unassumed host interop and unproved math facts.
   5. `Any`'s `Int` domain soundness (BigInts remain covered by `Any`, matching Jolt)."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.hosts :as hosts]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.literal :as lit]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.clj-model-support :as s :refer [run-op]]
            [writ.rng :as rng]
            [writ.spec :as spec]
            [writ.spec.fit :as fit]
            [writ.spec-demo.arith]
            [writ.spec-demo.arith-spec]
            [writ.spec-demo.calc]
            [writ.spec-demo.calc-spec]
            [writ.spec-demo.court-spec]
            [writ.spec-demo.hypot]
            [writ.spec-demo.hypot-spec]
            [writ.spec-demo.kernel-217-fixtures :as fx]
            [writ.spec-demo.lending-spec]
            [writ.spec-demo.member-spec]
            [writ.spec-demo.tree]
            [writ.spec-demo.tree-spec]))

(def ^:private this-ns 'writ.lean.clj-model-217-test)
(def ^:private fx-ns 'writ.spec-demo.kernel-217-fixtures)

(def ^:private bad-refusal-reasons
  #{:budget :timeout :max-rec-depth :error})

(defn- assert-checked!
  ([r] (assert-checked! r ""))
  ([r msg]
   (is (or (= :checked (:kernel r)) (= :kernel-checked (:status r)))
       (str msg " got: " (pr-str (select-keys r [:kernel :status :reason :detail :heartbeats]))))
   (is (some? (:axioms r)) (str msg " :axioms must be present"))
   (is (every? kl/allowed-axioms (:axioms r)) (str msg " unexpected axioms: " (pr-str (:axioms r))))))

(defn- assert-refused!
  ([r expected] (assert-refused! r expected ""))
  ([r expected msg]
   (is (or (= :not-checked (:kernel r)) (= :not-checked (:status r)))
       (str msg " expected refusal, got: " (pr-str r)))
   (is (not (contains? bad-refusal-reasons (:reason r)))
       (str msg " refused for non-semantic reason: " (pr-str (select-keys r [:reason :detail :heartbeats]))))
   (is (= expected (:reason r)) (str msg " got: " (pr-str (select-keys r [:reason :detail]))))))

;; the heartbeats are the limit; the wall clock is a safety stop, wide enough for a slow CI runner
(def ^:private law-opts {:max-heartbeats 2000000 :timeout-ms 300000})
(def ^:private data-law-opts {:max-heartbeats 10000000 :timeout-ms 600000})

(def ^:private arith-tenv
  '{Expr {:ctors {num {:fields [Int]} var {:fields [Keyword]}
                  add {:fields [Expr Expr]} mul {:fields [Expr Expr]} neg {:fields [Expr]}}
          :params []}})

(use-fixtures :once (fn [f] (kl/ensure-session!) (f)))

;; ── 1. Recursive data structural induction ──────────────────────────────────────────────

(deftest recursive-data-induction-positive-and-false-twins
  (let [pos-names '#{size-add evaluate-add evaluate-mul times-zero plus-zero}
        neg-names '#{false-size false-eval false-const-size}
        entries (mapv (fn [[nm prop]] {:law nm :status :proved :prop prop})
                      [['size-add '(forall [a Expr, b Expr]
                                     (= (writ.spec-demo.arith/size [:add a b])
                                        (+ 1 (writ.spec-demo.arith/size a) (writ.spec-demo.arith/size b))))]
                       ['evaluate-add '(forall [a Expr, b Expr, env (Map Keyword Int)]
                                         (= (writ.spec-demo.arith/evaluate [:add a b] env)
                                            (+ (writ.spec-demo.arith/evaluate a env)
                                               (writ.spec-demo.arith/evaluate b env))))]
                       ['evaluate-mul '(forall [a Expr, b Expr, env (Map Keyword Int)]
                                         (= (writ.spec-demo.arith/evaluate [:mul a b] env)
                                            (* (writ.spec-demo.arith/evaluate a env)
                                               (writ.spec-demo.arith/evaluate b env))))]
                       ['times-zero '(forall [x Expr]
                                       (= (writ.spec-demo.arith/simplify [:mul [:num 0] x]) [:num 0]))]
                       ['plus-zero '(forall [x Expr]
                                      (= (writ.spec-demo.arith/simplify [:add [:num 0] x])
                                         (writ.spec-demo.arith/simplify x)))]
                       ['false-size '(forall [a Expr, b Expr]
                                       (= (writ.spec-demo.arith/size [:add a b])
                                          (+ (writ.spec-demo.arith/size a) (writ.spec-demo.arith/size b))))]
                       ['false-eval '(forall [a Expr, b Expr, env (Map Keyword Int)]
                                       (= (writ.spec-demo.arith/evaluate [:add a b] env)
                                          (* (writ.spec-demo.arith/evaluate a env)
                                             (writ.spec-demo.arith/evaluate b env))))]
                       ['false-const-size '(forall [a Expr, b Expr]
                                             (= (writ.spec-demo.arith/size [:add a b]) 2))]])
        {:keys [results]} (kl/check-laws 'writ.spec-demo.arith-spec entries arith-tenv data-law-opts)]
    (is (= (into pos-names neg-names) (set (map :law results)))
        "all expected positive and negative laws must be present in results")
    (testing "arith Expr laws prove under standard Lean axioms"
      (doseq [r results :when (pos-names (:law r))]
        (assert-checked! (:kernel r) (str (:law r)))))
    (testing "false twins on Expr are refused with :script-failed (never budget/timeout)"
      (doseq [r results :when (neg-names (:law r))]
        (assert-refused! (:kernel r) :script-failed (str (:law r))))))
  (testing "tiny :max-heartbeats on a recursive data law returns :reason :budget (never swallowed as :script-failed)"
    (let [{:keys [results]} (kl/check-laws 'writ.spec-demo.arith-spec
                                           [{:law 'size-add :status :proved
                                             :prop '(forall [a Expr, b Expr]
                                                      (= (writ.spec-demo.arith/size [:add a b])
                                                         (+ 1 (writ.spec-demo.arith/size a) (writ.spec-demo.arith/size b))))}]
                                           arith-tenv {:max-heartbeats 500 :timeout-ms 15000})
          k (:kernel (first results))]
      (is (= :not-checked (:status k)) (pr-str k))
      (is (= :budget (:reason k)) (str "expected :budget, got: " (pr-str (select-keys k [:status :reason :detail :heartbeats])))))))

;; ── 2. Refinements with :build ──────────────────────────────────────────────────────────

(deftest build-refinements-sound-quantification-and-false-twins
  (let [tenv {:writ.spec/refines
              {'NonNegInt {:var 'n :base 'Int :pred '(<= 0 n) :build 'only-even-builder}
               'FloatRec {:var 'r :base '{:x Double} :pred '(map? r) :build 'mk-float}
               'BuiltRec {:var 'r :base '{:a Int} :pred true :build 'build-r :spec-ns fx-ns}
               'BuiltRecConst {:var 'r :base '{:a Int} :pred true :build 'build-r-const :spec-ns fx-ns}
               'BuiltInterop {:var 'r :base '{:a Int} :pred true :build 'build-r-interop :spec-ns fx-ns}
               'BuiltSafeMap {:var 'r :base '{:a Int} :pred '(map? r) :build 'build-safe-map :spec-ns fx-ns}
               'BuiltData {:var 'd :base 'Tag :pred true :build 'mk-ns-data :spec-ns fx-ns}
               'BuiltFloatData {:var 'd :base 'FloatBox :pred true :build 'mk-float-data :spec-ns fx-ns}
               'BuiltAny {:var 'x :base 'Any :pred true :build 'identity :spec-ns fx-ns}
               'BuiltFn {:var 'f :base '(-> Int Int) :pred true :build 'identity :spec-ns fx-ns}
               'BuiltMap {:var 'm :base '(Map Keyword Int) :pred true :build 'identity :spec-ns fx-ns}
               'BuiltVec {:var 'x :base '(Vec Int) :pred true :build 'build-entry :spec-ns fx-ns}
               'BuiltTuple {:var 'x :base '(Tuple Int Int) :pred true :build 'build-entry :spec-ns fx-ns}
               'BuiltList {:var 'x :base '(List Int) :pred true :build 'identity :spec-ns fx-ns}
               'BuiltNestedVec {:var 'r :base '{:xs (Vec Int)} :pred true :build 'identity :spec-ns fx-ns}
               'BuiltKeyword {:var 'k :base 'Keyword :pred true :build 'identity :spec-ns fx-ns}
               'BuiltSymbol {:var 's :base 'Symbol :pred true :build 'identity :spec-ns fx-ns}
               'RecT {:name 'R :var 'r :base '{:a Int} :pred '(writ.spec/record-of? r "R") :record true :build 'map->R}
               'BuiltOfRecT {:var 'r :base 'RecT :pred true :build 'identity :spec-ns fx-ns}}
              'Tag {:ctors {'a {:fields ['Int]}} :params []}
              'FloatBox {:ctors {'box {:fields ['Double]}} :params []}}]
    (testing "true law following from Base ∧ pred checks"
      (assert-checked!
       (kl/check-law this-ns 'nonneg-int-holds
                     '(forall [n NonNegInt] (<= 0 n)) tenv law-opts)
       "NonNegInt"))
    (testing "safe pure map builder translates cleanly with zero vrec and checks"
      (assert-checked!
       (kl/check-law this-ns 'safe-map-holds
                     '(forall [r BuiltSafeMap] (map? r)) tenv law-opts)
       "BuiltSafeMap"))
    (testing "false twin relying on non-surjective :build image is refused"
      (assert-refused!
       (kl/check-law this-ns 'nonneg-int-false-even
                     '(forall [n NonNegInt] (= 0 (mod n 2))) tenv law-opts)
       :script-failed "non-surjective :build must not assume builder image"))
    (testing ":build refinement calling map->R is refused as :unsupported-type (cannot prove false (not (record? r)))"
      (assert-refused!
       (kl/check-law this-ns 'false-record
                     '(forall [r BuiltRec] (not (record? r))) tenv law-opts)
       :unsupported-type "builder calling map->R must be refused"))
    (testing ":build refinement reading a defrecord constant or using host interop is refused as :unsupported-type"
      (assert-refused!
       (kl/check-law this-ns 'false-record-const
                     '(forall [r BuiltRecConst] (not (record? r))) tenv law-opts)
       :unsupported-type "builder reading defrecord constant must be refused")
      (assert-refused!
       (kl/check-law this-ns 'false-interop-builder
                     '(forall [r BuiltInterop] (map? r)) tenv law-opts)
       :unsupported-type "builder using host interop must be refused"))
    (testing ":build refinements outside the positive allowlist are refused"
      (doseq [[nm prop desc]
              [['float-rec-refused '(forall [r FloatRec] (map? r)) "Double base"]
               ['data-build-refused '(forall [d BuiltData] (= d d)) "data base (namespaced ctor keywords)"]
               ['float-data-build-refused '(forall [d BuiltFloatData] (= d d)) "data base containing Double"]
               ['any-build-refused '(forall [x BuiltAny] (= x x)) "Any base"]
               ['fn-build-refused '(forall [f BuiltFn] (= (f 1) (f 1))) "Fn base"]
               ['map-build-refused '(forall [m BuiltMap] (map? m)) "Map (vmap) base"]
               ['vec-build-refused '(forall [x BuiltVec] (not (map-entry? x))) "Vec base"]
               ['tuple-build-refused '(forall [x BuiltTuple] (not (map-entry? x))) "Tuple base"]
               ['list-build-refused '(forall [x BuiltList] (= x x)) "List base"]
               ['nested-vec-build-refused '(forall [r BuiltNestedVec] (map? r)) "nested Vec base"]
               ['kw-build-refused '(forall [k BuiltKeyword] (= k k)) "Keyword base"]
               ['sym-build-refused '(forall [s BuiltSymbol] (= s s)) "Symbol base"]
               ['rec-type-build-refused '(forall [r BuiltOfRecT] (map? r)) "record-type base"]]]
        (assert-refused!
         (kl/check-law this-ns nm prop tenv law-opts)
         :unsupported-type desc)))
    (testing "fit's built-refine-gen rejects a builder returning a value outside Base even when pred is true"
      (let [tenv (fit/type-env-of {:refines [{:name 'Bad :var 'xs :base '(Vec Int) :pred true
                                              :pred-name 'bad-vec-pred :build 'bad-vec-builder}]}
                                  fx-ns)
            g (get-in tenv [:writ.spec/refines 'Bad :gen])]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"makes values its predicate rejects"
                              ((:gen g) (rng/make-random 42) 5)))))
    (testing "lending-spec (uses :build spread) is kernel-checked end-to-end"
      (let [r (spec/check 'writ.spec-demo.lending-spec
                          {:cache false :adequacy false :coverage false :trials 5 :kernel {:max-heartbeats 500000 :timeout-ms 300000}})]
        (is (:ok r) (:message r))
        (doseq [l (:laws r)]
          (assert-checked! (:kernel l) (str "lending/" (:law l))))))))

;; ── 3. Core predicates, ops, literals, and source extraction ────────────────────────────

(deftest new-core-ops-agree-with-jolt
  (testing "nat-int?, pos-int?, neg-int? match Jolt on longs, BigInts, doubles, nil"
    (doseq [v [0 1 -1 Long/MAX_VALUE Long/MIN_VALUE 9223372036854775808N -9223372036854775809N 1.0 nil]]
      (doseq [[op f] [["CljM.natIntQ" nat-int?] ["CljM.posIntQ" pos-int?] ["CljM.negIntQ" neg-int?]]]
        (is (m/strict= (f v) (run-op op v)) (str op " " (pr-str v))))))
  (testing "abs agrees with Jolt on integers including Long/MIN_VALUE promotion (no claim on doubles/nil)"
    (doseq [v [0 -7 Long/MIN_VALUE 9223372036854775808N]]
      (is (m/strict= (abs v) (run-op "CljM.abs" v)) (str "abs " (pr-str v))))
    (is (= :none (run-op "CljM.abs" -0.0)))
    (is (= :none (run-op "CljM.abs" -1.5)))
    (is (= :none (run-op "CljM.abs" nil))))
  (testing "== agrees with Jolt on same-kind numbers and makes no claim on mixed/non-numbers"
    (doseq [[a b] [[0 0] [1 2] [9223372036854775808N 9223372036854775808N] [-0.0 0.0] [##NaN ##NaN]]]
      (is (m/strict= (== a b) (run-op "CljM.numEq" a b)) (str "== " a " " b)))
    (is (= :none (run-op "CljM.numEq" 1 1.0)))
    (is (= :none (run-op "CljM.numEq" nil 1))))
  (testing "compare agrees with Jolt on ints, bools, chars, nil (no claim on strings/keywords)"
    (doseq [[a b] [[1 2] [2 2] [3 2] [false true] [\a \b] [nil 1] [nil nil]]]
      (is (m/strict= (compare a b) (run-op "CljM.compare" a b)) (str "compare " (pr-str a) " " (pr-str b))))
    (is (= :none (run-op "CljM.compare" "a" "b")))
    (is (= :none (run-op "CljM.compare" :b :a))))
  (testing "seqable?, peek, pop, butlast agree with Jolt"
    (doseq [v [nil [1 2] '(1 2) {:a 1} #{1} "ab" 5]]
      (is (m/strict= (seqable? v) (run-op "CljM.seqableQ" v)) (str "seqable? " (pr-str v))))
    (doseq [v [nil [] [1 2 3] () '(1 2 3)]]
      (is (m/strict= (peek v) (run-op "CljM.peek" v)) (str "peek " (pr-str v)))
      (is (m/strict= (butlast v) (run-op "CljM.butlast" v)) (str "butlast " (pr-str v))))
    (doseq [v [nil [1 2 3] '(1 2 3)]]
      (is (m/strict= (pop v) (run-op "CljM.pop" v)) (str "pop " (pr-str v))))
    (is (= :none (run-op "CljM.pop" [])))
    (is (= :none (run-op "CljM.pop" ()))))
  (testing "clojure.string/trim agrees on ASCII and makes no claim on non-ASCII Unicode whitespace"
    (doseq [s ["" "  abc  " "\t\n\r x \f\u000B" "\u001C\u001Fhi\u001E"]]
      (is (m/strict= (str/trim s) (run-op "CljM.trim" s)) (str "trim " (pr-str s))))
    (is (= :none (run-op "CljM.trim" "\u2000")) "non-ASCII whitespace must be :none (no unsound claim)")))

(deftest new-core-ops-kernel-laws-positive-and-false-twins
  (testing "positive kernel laws over new ops, merge-with, indexed?, Name?, and computed-key map literals"
    (doseq [[nm prop]
            [['nat-int-def '(forall [x Int] (= (nat-int? x) (and (int? x) (not (neg? x)))))]
             ['pos-implies-nat '(forall [x Int] (=> (pos-int? x) (nat-int? x)))]
             ['neg-not-nat '(forall [x Int] (=> (neg-int? x) (not (nat-int? x))))]
             ['abs-nonneg '(forall [x Int] (<= 0 (abs x)))]
             ['compare-refl '(forall [x Int] (= 0 (compare x x)))]
             ['computed-key-map '(forall [k Keyword, v Int] (= v (get {k v} k)))]
             ['trim-lit '(= "hi" (clojure.string/trim "  hi\t\n"))]
             ['peek-vec '(forall [x Int, y Int] (= y (peek [x y])))]
             ['merge-with-add '(forall [x Int, y Int] (= (+ x y) (get (merge-with + {:a x} {:a y :b 1}) :a)))]
             ['merge-with-one '(forall [x Int] (= {:a x} (merge-with + {:a x})))]
             ['indexed-valid '(forall [k Keyword, v Int] (writ.spec/indexed? :id [] {k {:id k :v v}}))]
             ['refine-pred-allowed '(forall [b Bool] (= b (writ.spec-demo.lending-spec/Allowed? b)))]
             ['const-prov-lit '(= 42 writ.spec-demo.kernel-217-fixtures/const-num)]
             ['const-prov-computed '(= 42 writ.spec-demo.kernel-217-fixtures/const-computed)]
             ['const-map-entry-pred '(map-entry? writ.spec-demo.kernel-217-fixtures/map-entry-const)]
             ['const-map-entry-key '(= 1 (key writ.spec-demo.kernel-217-fixtures/map-entry-const))]]]
      (assert-checked! (kl/check-law this-ns nm prop {} law-opts) (str nm))))
  (testing "false twins over new ops, merge-with, indexed?, Name?, and MapEntry constants are refused with :script-failed"
    (doseq [[nm prop]
            [['nat-implies-pos-false '(forall [x Int] (=> (nat-int? x) (pos-int? x)))]
             ['abs-pos-false '(forall [x Int] (< 0 (abs x)))]
             ['computed-key-wrong '(forall [k Keyword, v Int] (= 0 (get {k v} k)))]
             ['peek-wrong '(forall [x Int, y Int] (= x (peek [x y])))]
             ['merge-with-wrong '(forall [x Int, y Int] (= x (get (merge-with + {:a x} {:a y}) :a)))]
             ['indexed-mismatch '(forall [k Keyword, v Int] (writ.spec/indexed? :id [] {:other {:id k :v v}}))]
             ['refine-pred-allowed-false '(forall [b Bool] (writ.spec-demo.lending-spec/Allowed? b))]
             ['const-map-entry-false '(not (map-entry? writ.spec-demo.kernel-217-fixtures/map-entry-const))]]]
      (assert-refused! (kl/check-law this-ns nm prop {} law-opts) :script-failed (str nm))))
  (testing "constant provenance refuses a def whose runtime value diverges from its source"
    (with-redefs [fx/const-num 99]
      (assert-refused!
       (kl/check-law this-ns 'const-diverged '(= 99 writ.spec-demo.kernel-217-fixtures/const-num) {} law-opts)
       :unsupported-form "diverged def constant must be refused"))))

;; ── 3b. Symbol constant identity (round-trippable-sym?) ─────────────────────────────────

(deftest symbol-constant-identity-soundness
  (testing "non-round-trippable symbol constants, nested data, computed keys, and quotes are refused"
    (doseq [[nm prop desc]
            [['false-symbol '(= writ.spec-demo.kernel-217-fixtures/bad-sym-a writ.spec-demo.kernel-217-fixtures/bad-sym-b) "direct def symbol collision"]
             ['false-nested-symbol '(= writ.spec-demo.kernel-217-fixtures/bad-sym-vec-a writ.spec-demo.kernel-217-fixtures/bad-sym-vec-b) "nested vector symbol collision"]
             ['false-computed-key-symbol '(= {writ.spec-demo.kernel-217-fixtures/bad-sym-a 1} {writ.spec-demo.kernel-217-fixtures/bad-sym-b 1}) "computed map key symbol collision"]
             ['false-quoted-symbol (list '= (list 'quote fx/bad-sym-a) (list 'quote fx/bad-sym-b)) "quoted symbol collision"]
             ['false-keyword '(= writ.spec-demo.kernel-217-fixtures/bad-kw-a writ.spec-demo.kernel-217-fixtures/bad-kw-b) "direct def keyword collision"]]]
      (assert-refused!
       (kl/check-law this-ns nm prop {} law-opts)
       :unsupported-form desc)))
  (testing "round-trippable ordinary symbols including '/ and 'clojure.core// check soundly"
    (doseq [[nm prop]
            [['sym-plain '(= 'foo 'foo)]
             ['sym-ns '(= 'foo/bar 'foo/bar)]
             ['sym-slash '(= '/ '/)]
             ['sym-core-slash '(= 'clojure.core// 'clojure.core//)]
             ['sym-slash-distinct '(not= '/ 'clojure.core//)]
             ['sym-def-slash '(= writ.spec-demo.kernel-217-fixtures/good-sym-slash '/)]
             ['sym-def-distinct '(not= writ.spec-demo.kernel-217-fixtures/good-sym-slash writ.spec-demo.kernel-217-fixtures/good-sym-core-slash)]]]
      (assert-checked! (kl/check-law this-ns nm prop {} law-opts) (str nm)))))

;; ── 3c. Unicode scalar char soundness (valid-char?) ─────────────────────────────────────

(deftest char-scalar-value-soundness
  (testing "valid Unicode scalar chars check soundly"
    (doseq [[nm prop]
            [['char-def-eq '(= \a writ.spec-demo.kernel-217-fixtures/good-char)]
             ['char-def-distinct '(not= writ.spec-demo.kernel-217-fixtures/zero-char writ.spec-demo.kernel-217-fixtures/good-char)]]]
      (assert-checked! (kl/check-law this-ns nm prop {} law-opts) (str nm))))
  (testing "surrogate chars (via def constant or direct literal) are refused with :unsupported-form"
    (doseq [[nm prop desc]
            [['false-surrogate-def '(= writ.spec-demo.kernel-217-fixtures/surrogate-char writ.spec-demo.kernel-217-fixtures/zero-char)
              "surrogate low-bound def constant"]
             ['false-surrogate-hi-def '(= writ.spec-demo.kernel-217-fixtures/surrogate-char-hi writ.spec-demo.kernel-217-fixtures/zero-char)
              "surrogate high-bound def constant"]
             ['false-surrogate-direct (list '= (char 55296) (char 0))
              "direct surrogate char literal"]]]
      (assert-refused! (kl/check-law this-ns nm prop {} law-opts) :unsupported-form desc)))
  (testing "valid-char? and encoders accept scalar bounds and reject surrogates"
    (is (not (m/valid-char? (char 55296))))
    (is (not (m/valid-char? (char 57343))))
    (is (m/valid-char? (char 0)))
    (is (m/valid-char? (char 0xD7FF)))
    (is (m/valid-char? (char 0xE000)))
    (is (m/valid-char? (char 0x10FFFF)))
    (is (thrown? clojure.lang.ExceptionInfo (m/encode (char 55296))))
    (is (thrown? clojure.lang.ExceptionInfo (tr/literal (char 55296))))
    (is (thrown? clojure.lang.ExceptionInfo (lit/value-expr (char 55296))))))

;; ── 4. Assumed host members & unassumed interop ─────────────────────────────────────────

(deftest assumed-host-members-and-soundness-refusals
  (testing "hypot-spec totality laws check with exact :assumes naming total pure signatures"
    (let [tenv {:writ.spec/refines {'Coord {:var 'x :base 'Double :pred true}}}
          r-hypot (kl/check-law 'writ.spec-demo.hypot-spec 'hypot:total
                                '(forall [x Coord, y Double] (number? (writ.spec-demo.hypot/hypot x y)))
                                tenv law-opts)
          r-norm (kl/check-law 'writ.spec-demo.hypot-spec 'norm:total
                               '(forall [x Coord, y Double] (number? (writ.spec-demo.hypot/norm x y)))
                               tenv law-opts)]
      (assert-checked! r-hypot "hypot:total")
      (is (= "total pure host signature: Math/sqrt [Double -> Double]" (:assumes r-hypot)))
      (assert-checked! r-norm "norm:total")
      (is (= "total pure host signatures: Math/abs [Double -> Double], Math/sqrt [Double -> Double]"
             (:assumes r-norm)))))
  (testing "assumed Double return covers integers too (Math/round returning long cannot prove not integer?)"
    (with-redefs [writ.spec.instrument/entry
                  (fn [ns _] (when (= ns this-ns) {:assumes {'Math/round {:params '[Double] :ret 'Double}}}))]
      (let [r (kl/check-law this-ns 'false-round
                            '(forall [x Double] (not (integer? (Math/round x))))
                            {} law-opts)]
        (assert-refused! r :script-failed "Math/round returns integer, must not prove (not (integer? ...))")
        (is (str/includes? (str (:detail r)) "Proof incomplete") (pr-str r)))))
  (testing "Math/floorDiv at zero: unassumed is refused, assumed records explicit totality assumption in :assumes"
    (assert-refused!
     (kl/check-law this-ns 'unassumed-floordiv
                   '(forall [x Int] (= (Math/floorDiv x 0) (Math/floorDiv x 0)))
                   {} law-opts)
     :unsupported-form "unassumed Math/floorDiv")
    (with-redefs [writ.spec.instrument/entry
                  (fn [ns _] (when (= ns this-ns) {:assumes {'Math/floorDiv {:params '[Int Int] :ret 'Int}}}))]
      (let [r (kl/check-law this-ns 'assumed-floordiv-zero
                            '(forall [x Int] (= (Math/floorDiv x 0) (Math/floorDiv x 0)))
                            {} law-opts)]
        (assert-checked! r "assumed Math/floorDiv is quantified as total pure fn")
        (is (= "total pure host signature: Math/floorDiv [Int Int -> Int]" (:assumes r))))))
  (testing "host resolution checks vars/aliases first and keys strictly by fully-qualified class name"
    (let [alias-ns-sym 'writ.lean.clj-model-217-alias-tmp
          alias-ns (create-ns alias-ns-sym)]
      (try
        (binding [*ns* alias-ns]
          (clojure.core/refer-clojure)
          (alias 'Math fx-ns))
        (is (= ["java.lang.Math" "abs"] (hosts/resolve-member (the-ns this-ns) 'Math/abs)))
        (is (= ["java.lang.Math" "abs"] (hosts/resolve-member (the-ns this-ns) 'java.lang.Math/abs)))
        (is (nil? (hosts/resolve-member alias-ns 'Math/alias-abs))
            "a var resolved through namespace alias Math must never be treated as java.lang.Math")
        (is (nil? (hosts/resolve-member alias-ns 'Math/abs))
            "a namespace alias Math must shadow java.lang.Math even for unmapped members")
        (let [r (with-redefs [writ.spec.instrument/entry
                              (fn [ns _] (when (= ns alias-ns-sym)
                                           {:assumes {'java.lang.Math/abs {:params '[Int] :ret 'Int}}}))]
                  (kl/check-law alias-ns-sym 'alias-calls-clj-var
                                '(forall [x Int] (= (+ x 1) (Math/alias-abs x)))
                                {} law-opts))]
          (assert-checked! r "alias Math/alias-abs must resolve to Clojure var")
          (is (nil? (:assumes r)) "Clojure var call must not claim a host assumption"))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"interop"
                              (tr/translate '(fn [x] (Math/abs x)) this-ns nil
                                            {:arity 1 :assumed-hosts {["com.other.Math" "abs"] {:index 0 :arity 1}}}))
            "same simple class name from another package must never match java.lang.Math")
        (finally (remove-ns alias-ns-sym)))))
  (testing "unproved mathematical fact about assumed Math/sqrt is refused"
    (assert-refused!
     (kl/check-law 'writ.spec-demo.hypot-spec 'sqrt-not-int
                   '(forall [x Double] (int? (Math/sqrt x)))
                   {} law-opts)
     :script-failed "assumed Math/sqrt returns Double (number?), not int?")
    (assert-refused!
     (kl/check-law 'writ.spec-demo.hypot-spec 'sqrt-not-fabricated
                   '(forall [x Double] (= (writ.spec-demo.hypot/hypot x 0.0) 0))
                   {} law-opts)
     :script-failed "assumed Math/sqrt must not fabricate values"))
  (testing "unassumed host interop is still refused as :unsupported-form"
    (assert-refused!
     (kl/check-law this-ns 'unassumed-sin
                   '(forall [x Double] (= (Math/sin x) (Math/sin x)))
                   {} law-opts)
     :unsupported-form "unassumed Math/sin")))

;; ── 5. Any's Int domain covers BigInts soundly ──────────────────────────────────────────

(deftest any-int-domain-covers-bigints-soundly
  (testing "true law on Any using nat-int? checks"
    (assert-checked!
     (kl/check-law this-ns 'any-nat-int-is-int
                   '(forall [x Any] (=> (nat-int? x) (and (int? x) (not (neg? x)))))
                   {} law-opts)
     "Any nat-int?"))
  (testing "false law claiming every integer? in Any fits in 64-bit int? is refused"
    (assert-refused!
     (kl/check-law this-ns 'any-integer-is-int-false
                   '(forall [x Any] (=> (integer? x) (int? x)))
                   {} law-opts)
     :script-failed "Any includes BigInts where integer? is true and int? is false")))
