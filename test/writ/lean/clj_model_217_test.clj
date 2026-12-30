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
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model-support :as s :refer [run-op]]
            [writ.spec :as spec]
            [writ.spec-demo.arith]
            [writ.spec-demo.arith-spec]
            [writ.spec-demo.calc]
            [writ.spec-demo.calc-spec]
            [writ.spec-demo.court-spec]
            [writ.spec-demo.hypot]
            [writ.spec-demo.hypot-spec]
            [writ.spec-demo.lending-spec]
            [writ.spec-demo.member-spec]
            [writ.spec-demo.tree]
            [writ.spec-demo.tree-spec]))

(def ^:private this-ns 'writ.lean.clj-model-217-test)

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

(def ^:private law-opts {:max-heartbeats 2000000 :timeout-ms 45000})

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
        {:keys [results]} (kl/check-laws 'writ.spec-demo.arith-spec entries arith-tenv law-opts)]
    (testing "arith Expr laws prove under standard Lean axioms"
      (doseq [r results :when (pos-names (:law r))]
        (assert-checked! (:kernel r) (str (:law r)))))
    (testing "false twins on Expr are refused with :script-failed (never budget/timeout)"
      (doseq [r results :when (neg-names (:law r))]
        (assert-refused! (:kernel r) :script-failed (str (:law r)))))))

;; ── 2. Refinements with :build ──────────────────────────────────────────────────────────

(deftest build-refinements-sound-quantification-and-false-twins
  (let [tenv {:writ.spec/refines
              {'NonNegInt {:var 'n :base 'Int :pred '(<= 0 n) :build 'only-even-builder}
               'FloatRec {:var 'r :base '{:x Double} :pred '(map? r) :build 'mk-float}}}]
    (testing "true law following from Base ∧ pred checks"
      (assert-checked!
       (kl/check-law this-ns 'nonneg-int-holds
                     '(forall [n NonNegInt] (<= 0 n)) tenv law-opts)
       "NonNegInt"))
    (testing "false twin relying on non-surjective :build image is refused"
      (assert-refused!
       (kl/check-law this-ns 'nonneg-int-false-even
                     '(forall [n NonNegInt] (= 0 (mod n 2))) tenv law-opts)
       :script-failed "non-surjective :build must not assume builder image"))
    (testing ":build refinement over Double base is refused as :unsupported-type"
      (assert-refused!
       (kl/check-law this-ns 'float-rec-refused
                     '(forall [r FloatRec] (map? r)) tenv law-opts)
       :unsupported-type "Double base"))
    (testing "lending-spec (uses :build spread) is kernel-checked end-to-end"
      (let [r (spec/check 'writ.spec-demo.lending-spec
                          {:cache false :adequacy false :coverage false :trials 5 :kernel {:max-heartbeats 500000 :timeout-ms 15000}})]
        (is (:ok r) (:message r))
        (doseq [l (:laws r)]
          (assert-checked! (:kernel l) (str "lending/" (:law l))))))))

;; ── 3. Core predicates, ops, literals, and source extraction ────────────────────────────

(deftest new-core-ops-agree-with-jolt
  (testing "nat-int?, pos-int?, neg-int? match Jolt on longs, BigInts, doubles, nil"
    (doseq [v [0 1 -1 Long/MAX_VALUE Long/MIN_VALUE 9223372036854775808N -9223372036854775809N 1.0 nil]]
      (doseq [[op f] [["CljM.natIntQ" nat-int?] ["CljM.posIntQ" pos-int?] ["CljM.negIntQ" neg-int?]]]
        (is (m/strict= (f v) (run-op op v)) (str op " " (pr-str v))))))
  (testing "abs agrees with Jolt including Long/MIN_VALUE promotion and -0.0"
    (doseq [v [0 -7 Long/MIN_VALUE 9223372036854775808N -0.0 -1.5]]
      (is (m/strict= (abs v) (run-op "CljM.abs" v)) (str "abs " (pr-str v))))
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
  (testing "positive kernel laws over new ops and computed-key map literals"
    (doseq [[nm prop]
            [['nat-int-def '(forall [x Int] (= (nat-int? x) (and (int? x) (not (neg? x)))))]
             ['pos-implies-nat '(forall [x Int] (=> (pos-int? x) (nat-int? x)))]
             ['neg-not-nat '(forall [x Int] (=> (neg-int? x) (not (nat-int? x))))]
             ['abs-nonneg '(forall [x Int] (<= 0 (abs x)))]
             ['compare-refl '(forall [x Int] (= 0 (compare x x)))]
             ['computed-key-map '(forall [k Keyword, v Int] (= v (get {k v} k)))]
             ['trim-lit '(= "hi" (clojure.string/trim "  hi\t\n"))]
             ['peek-vec '(forall [x Int, y Int] (= y (peek [x y])))]]]
      (assert-checked! (kl/check-law this-ns nm prop {} law-opts) (str nm))))
  (testing "false twins over new ops are refused with :script-failed"
    (doseq [[nm prop]
            [['nat-implies-pos-false '(forall [x Int] (=> (nat-int? x) (pos-int? x)))]
             ['abs-pos-false '(forall [x Int] (< 0 (abs x)))]
             ['computed-key-wrong '(forall [k Keyword, v Int] (= 0 (get {k v} k)))]
             ['peek-wrong '(forall [x Int, y Int] (= x (peek [x y])))]]]
      (assert-refused! (kl/check-law this-ns nm prop {} law-opts) :script-failed (str nm)))))

;; ── 4. Assumed host members & unassumed interop ─────────────────────────────────────────

(deftest assumed-host-members-and-soundness-refusals
  (testing "hypot-spec totality laws check with :assumes naming Math/sqrt and Math/abs"
    (let [tenv {:writ.spec/refines {'Coord {:var 'x :base 'Double :pred true}}}
          r-hypot (kl/check-law 'writ.spec-demo.hypot-spec 'hypot:total
                                '(forall [x Coord, y Double] (number? (writ.spec-demo.hypot/hypot x y)))
                                tenv law-opts)
          r-norm (kl/check-law 'writ.spec-demo.hypot-spec 'norm:total
                               '(forall [x Coord, y Double] (number? (writ.spec-demo.hypot/norm x y)))
                               tenv law-opts)]
      (doseq [[ln r] [['hypot:total r-hypot] ['norm:total r-norm]]]
        (assert-checked! r (str ln))
        (is (seq (:assumes r)) (str ln " must record :assumes")))))
  (testing "unproved mathematical fact about assumed Math/sqrt is refused"
    (assert-refused!
     (kl/check-law 'writ.spec-demo.hypot-spec 'sqrt-not-int
                   '(forall [x Double] (int? (Math/sqrt x)))
                   {} law-opts)
     :script-failed "assumed Math/sqrt returns Double, not Int")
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
