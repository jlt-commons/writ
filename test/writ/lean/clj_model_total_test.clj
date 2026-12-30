(ns writ.lean.clj-model-total-test
  "writ-c7d.131: `clj_model_total` (writ.lean.clj-model.total) proves a conformance goal by
   following the model's term, deciding its conditions where it can and splitting only where
   it cannot. Its lemmas are kernel theorems on no sorry; what it builds is checked by the
   kernel like any proof. A model that does not answer on some branch (an `nth` or `assoc` past
   the end of a vector, a step that throws) is refused, by the tactic and by the default script
   it is part of."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.config :as config]
            [writ.lean.env :as env]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.finite :as fin]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.clj-model.split :as split]
            [writ.lean.clj-model.total :as total]
            [writ.lean.clj-model.total-deep :as deep]
            [writ.lean.clj-model.total-cache :as tcache]
            [writ.lean.clj-model.total-range :as tr]
            [writ.lean.clj-model.total-terms :as tt]
            [writ.lean.expr :as e]
            [writ.lean.level :as wlvl]
            [writ.lean.name :as wname]
            [writ.lean.tactic.proof :as tp]
            [writ.lean.clj-model-support :as s :refer [lookup]]))

(def ^:private this-ns 'writ.lean.clj-model-total-test)

(def ^:private conforming
  "[f params source jolt-fn inputs]: Bool laws over a vector and an index, true wherever they
   answer, whose element tests simp does not settle under their binder. The model's `range`
   answers up to 2^31 - 1 elements, so a law over `(range (count v))` bounds the count."
  [['t-every-nth '[v :- (List Bool)]
    '(fn [v] (if (< (count v) 1000) (every? (fn [i] (boolean? (nth v i))) (range (count v))) true))
    (fn [v] (if (< (count v) 1000) (every? (fn [i] (boolean? (nth v i))) (range (count v))) true))
    [[[]] [[true]] [[true false true]]]]
   ['t-assoc-keeps-count '[v :- (List Bool), i :- Nat]
    '(fn [v i] (if (and (< i (count v)) (< i 1000)) (= (count (assoc v i false)) (count v)) true))
    (fn [v i] (if (and (< i (count v)) (< i 1000)) (= (count (assoc v i false)) (count v)) true))
    [[[] 0] [[false] 0] [[true false] 1] [[true] 5]]]
   ['t-every-assoc '[v :- (List Bool)]
    '(fn [v] (if (< (count v) 1000) (every? (fn [i] (every? boolean? (assoc v i false))) (range (count v))) true))
    (fn [v] (if (< (count v) 1000) (every? (fn [i] (every? boolean? (assoc v i false))) (range (count v))) true))
    [[[]] [[true]] [[true false true]]]]
   ;; writ-c7d.156: a branch only the two every? facts rule out together (every? of w, and not
   ;; every? of w-or-v: some index has w and not w-or-v), refuted by that index
   ['t-every-pair '[v :- (List Bool), w :- (List Bool)]
    '(fn [v w] (if (and (< (count v) 1000) (= (count v) (count w)) (every? (fn [i] (w i)) (range (count v))))
                 (if (every? (fn [i] (or (w i) (v i))) (range (count v))) true (v (count v)))
                 true))
    (fn [v w] (if (and (< (count v) 1000) (= (count v) (count w)) (every? (fn [i] (w i)) (range (count v))))
                (if (every? (fn [i] (or (w i) (v i))) (range (count v))) true (v (count v)))
                true))
    [[[] []] [[true] [true]] [[false true] [true true]]]]
   ;; ewd840-n's rank:initiate-probe in small: every element past 0 holds, so after (assoc v 0
   ;; true) all do, which the every? stated at an index the path reads shows
   ['t-every-at '[v :- (List Bool)]
    '(fn [v] (if (and (< (count v) 1000) (pos? (count v)) (every? (fn [i] (or (<= i 0) (v i))) (range (count v))))
               (if (every? (fn [i] ((assoc v 0 true) i)) (range (count v))) true (v (count v)))
               true))
    (fn [v] (if (and (< (count v) 1000) (pos? (count v)) (every? (fn [i] (or (<= i 0) (v i))) (range (count v))))
              (if (every? (fn [i] ((assoc v 0 true) i)) (range (count v))) true (v (count v)))
              true))
    [[[true]] [[false true]] [[false true true]]]]
   ;; issue #222: ewd840-n's pass-token List.all-over-set pattern: every element past i holds,
   ;; so after (assoc v i true) every element past (dec i) holds (CljM.all_range0_imp)
   ['t-every-set-pass-token '[v :- (List Bool), i :- Nat]
    '(fn [v i]
       (if (and (< 0 i) (< i (count v)) (< (count v) 1000)
                (every? (fn [k] (or (<= k i) (v k))) (range (count v))))
         (let [w (assoc v i true)]
           (if (every? (fn [k] (or (<= k (dec i)) (w k))) (range (count v)))
             true
             (v (count v))))
         true))
    (fn [v i]
      (if (and (< 0 i) (< i (count v)) (< (count v) 1000)
               (every? (fn [k] (or (<= k i) (v k))) (range (count v))))
        (let [w (assoc v i true)]
          (if (every? (fn [k] (or (<= k (dec i)) (w k))) (range (count v)))
            true
            (v (count v))))
        true))
    [[[false false true] 1] [[false true] 1] [[false false false true] 2]]]
   ;; issue #222: contrapositive of pass-token's List.all-over-set: if not every element past i
   ;; holds, setting v at i cannot make every element past (dec i) hold (CljM.all_range0_false_of)
   ['t-every-set-pass-token-false-prop '[v :- (List Bool), i :- Nat]
    '(fn [v i]
       (if (and (< 0 i) (< i (count v)) (< (count v) 1000)
                (not (every? (fn [k] (or (<= k i) (v k))) (range (count v)))))
         (let [w (assoc v i true)]
           (if (every? (fn [k] (or (<= k (dec i)) (w k))) (range (count v)))
             (v (count v))
             true))
         true))
    (fn [v i]
      (if (and (< 0 i) (< i (count v)) (< (count v) 1000)
               (not (every? (fn [k] (or (<= k i) (v k))) (range (count v)))))
        (let [w (assoc v i true)]
          (if (every? (fn [k] (or (<= k (dec i)) (w k))) (range (count v)))
            (v (count v))
            true))
        true))
    [[[false false false] 1] [[true false false] 1] [[false false false false] 2]]]
   ;; writ-c7d.155: `=` of two maps holding a vector of unknown length, its fuel their sizes:
   ;; the maps' entries stepped by lemma, the vector with one element set by CljM.eqF_chain_set
   ['t-state-neq '[v :- (List Bool), n :- Nat]
    '(fn [v n] (if (and (pos? (count v)) (< (count v) 1000)) (not= {:a v :n n} {:a (assoc v 0 true) :n n}) true))
    (fn [v n] (if (and (pos? (count v)) (< (count v) 1000)) (not= {:a v :n n} {:a (assoc v 0 true) :n n}) true))
    [[[true] 0] [[false true] 3]]]
   ;; some over (range (count v)) that must hold for the law to answer, by the index 0
   ['t-some-range '[v :- (List Bool)]
    '(fn [v] (if (and (pos? (count v)) (< (count v) 1000)) (if (some (fn [i] (= i 0)) (range (count v))) true (v (count v))) true))
    (fn [v] (if (and (pos? (count v)) (< (count v) 1000)) (if (some (fn [i] (= i 0)) (range (count v))) true (v (count v))) true))
    [[[]] [[true]] [[false true]]]]])

(def ^:private not-conforming
  "[f params source witness]: a step that throws on some input of the declared types, so the
   model makes no claim there and there is no proof."
  [['t-nth-past '[v :- (List Bool)]
    '(fn [v] (if (< (count v) 1000) (every? (fn [i] (boolean? (nth v (inc i)))) (range (count v))) true))
    [[true]]]
   ['t-assoc-past '[v :- (List Bool)]
    '(fn [v] (if (< (count v) 1000) (every? (fn [i] (vector? (assoc v (inc (inc i)) false))) (range (count v))) true))
    [[true]]]
   ;; an index past 2^31 - 1 is not an int: assoc throws on a vector that long
   ['t-assoc-unbounded '[v :- (List Bool), i :- Nat]
    '(fn [v i] (if (< i (count v)) (= (count (assoc v i false)) (count v)) true))
    nil]
   ['t-range-unbounded '[v :- (List Bool)] '(fn [v] (every? (fn [i] (boolean? (nth v i))) (range (count v))))
    nil]
   ['t-branch-throws '[v :- (List Bool), i :- Nat] '(fn [v i] (if (pos? i) (boolean? (nth v 0)) true))
    [[] 1]]
   ;; t-every-pair's false twin: w-and-v can fail where w holds, and then the read past the end throws
   ['t-every-pair-false '[v :- (List Bool), w :- (List Bool)]
    '(fn [v w] (if (and (< (count v) 1000) (= (count v) (count w)) (every? (fn [i] (w i)) (range (count v))))
                 (if (every? (fn [i] (and (w i) (v i))) (range (count v))) true (v (count v)))
                 true))
    [[false] [true]]]
   ;; t-every-at's: the element set is 1, and element 0 may be false
   ['t-every-at-false '[v :- (List Bool)]
    '(fn [v] (if (and (< (count v) 1000) (pos? (count v)) (every? (fn [i] (or (<= i 0) (v i))) (range (count v))))
               (if (every? (fn [i] ((assoc v 1 true) i)) (range (count v))) true (v (count v)))
               true))
    [[false true]]]
   ;; t-every-set-pass-token's false twins: setting i to false, or lowering the threshold past
   ;; (dec i), leaves an element where the new every? is false and the else branch throws
   ['t-every-set-pass-token-false '[v :- (List Bool), i :- Nat]
    '(fn [v i]
       (if (and (< 0 i) (< i (count v)) (< (count v) 1000)
                (every? (fn [k] (or (<= k i) (v k))) (range (count v))))
         (let [w (assoc v i false)]
           (if (every? (fn [k] (or (<= k (dec i)) (w k))) (range (count v)))
             true
             (v (count v))))
         true))
    [[true false] 1]]
   ['t-every-set-pass-token-shift-false '[v :- (List Bool), i :- Nat]
    '(fn [v i]
       (if (and (< 1 i) (< i (count v)) (< (count v) 1000)
                (every? (fn [k] (or (<= k i) (v k))) (range (count v))))
         (let [w (assoc v i true)]
           (if (every? (fn [k] (or (<= k (dec (dec i))) (w k))) (range (count v)))
             true
             (v (count v))))
         true))
    [[false false true] 2]]
   ;; t-every-set-pass-token-false-prop's false twin: setting (inc i) to true can satisfy the
   ;; new every? even when the old one was false, entering (v (count v))
   ['t-every-set-pass-token-false-prop-false '[v :- (List Bool), i :- Nat]
    '(fn [v i]
       (if (and (< 0 i) (< (inc i) (count v)) (< (count v) 1000)
                (not (every? (fn [k] (or (<= k i) (v k))) (range (count v)))))
         (let [w (assoc v (inc i) true)]
           (if (every? (fn [k] (or (<= k (dec i)) (w k))) (range (count v)))
             (v (count v))
             true))
         true))
    [[true true false] 1]]
   ;; t-state-neq's: a vector of doubles, whose `=` makes no claim on a NaN (Jolt's
   ;; (= ##NaN ##NaN) is false): no CljM.eqTotV of its elements, so no answer shown
   ['t-state-neq-double '[v :- (List Float), n :- Nat]
    '(fn [v n] (if (and (pos? (count v)) (< (count v) 1000)) (not= {:a v :n n} {:a (assoc v 0 1.0) :n n}) true))
    nil]
   ;; t-some-range's: no index is 5 in a vector shorter than 6, and then the read past the end throws
   ['t-some-range-false '[v :- (List Bool)]
    '(fn [v] (if (and (pos? (count v)) (< (count v) 1000)) (if (some (fn [i] (= i 5)) (range (count v))) true (v (count v))) true))
    [[true]]]])

(use-fixtures :once
  (fn [f] (s/setup (fn []
                     (doseq [[n params src] (concat conforming not-conforming)]
                       (b/define-modelled! n params 'Bool src this-ns))
                     (f)))))

(defn- total-script
  "The default script up to `clj_model_total`, which must then close every goal: no splits of
   the whole goal after it, no try."
  [f]
  (let [s (b/conformance-script f)
        i (.indexOf s '(all_goals (try (clj_model_total))))]
    (assert (pos? i) "the default script runs clj_model_total")
    (conj (subvec s 0 i) '(all_goals (clj_model_total)))))

(defn- prove!
  "prove-conforms! of f by `script` under the 10M heartbeat budget a law's check has."
  [f script]
  (config/with-limits (config/heartbeats-left 10000000) nil
    (binding [a/*verbose* false] (b/prove-conforms! f script))))

(defn- rechecked? [n]
  (let [{:keys [type value]} (lookup n)]
    (env/verifies? (a/env) type value)))

(defn- cause-chain [ex] (take-while some? (iterate ex-cause ex)))

(defn- unexpected-stop? [ex]
  (some (fn [t]
          (let [d (ex-data t)]
            (or (not (instance? clojure.lang.ExceptionInfo t))
                (config/budget-error? t)
                (some? (config/stop-limit t))
                (#{:budget :timeout :max-rec-depth} (:limit d))
                (#{:budget :timeout} (:reason d))
                (::total/out-of-steps d))))
        (cause-chain ex)))

(defn- ex-summary [ex]
  (mapv (fn [t]
          (let [d (ex-data t)]
            {:class (type t)
             :msg (ex-message t)
             :data (select-keys d [:kind :limit :reason ::total/failed ::total/out-of-steps :failed-tactic])
             :open-goals (count (:goals (:ps d)))}))
        (cause-chain ex)))

(defn- assert-total-refused! [f msg]
  (let [r (try (prove! f (total-script f)) (catch Throwable t t))]
    (is (instance? clojure.lang.ExceptionInfo r) (str msg ": expected ExceptionInfo, got " (type r)))
    (when (instance? clojure.lang.ExceptionInfo r)
      (let [d (ex-data r)]
        (is (= :tactic-error (:kind d)) (str msg ": " (pr-str (ex-summary r))))
        (is (true? (::total/failed d)) (str msg ": " (pr-str (ex-summary r))))
        (is (not (unexpected-stop? r)) (str msg ": unexpected stop " (pr-str (ex-summary r))))))))

(defn- assert-default-script-refused! [f msg]
  (let [r (try (prove! f []) (catch Throwable t t))]
    (is (instance? clojure.lang.ExceptionInfo r) (str msg ": expected ExceptionInfo, got " (type r)))
    (when (instance? clojure.lang.ExceptionInfo r)
      (let [d (ex-data r)]
        (is (not (unexpected-stop? r)) (str msg ": unexpected stop " (pr-str (ex-summary r))))
        (is (or (and (:ps d) (seq (:goals (:ps d))))
                (and (= :tactic-error (:kind d)) (not (::total/failed d))))
            (str msg ": expected default-script refusal, got " (pr-str (ex-summary r))))))))

(deftest the-lemmas-are-kernel-theorems
  ;; the library, as a proof installs it: the list lemmas some of these speak of come first
  (proof/install-library!)
  (doseq [form total/lemma-forms
          :let [n (str (second form))
                def? (= 'writ.lean.core/defn (first form))]]
    ;; a definition the lemmas state their conditions with (CljM.eqTotV) is no theorem
    (is (= (if def? :def :thm) (:kind (lookup n))) n)
    (when-not def? (is (rechecked? n) (str n " kernel-checks on its own")))
    (is (every? #{"propext" "Quot.sound" "Classical.choice"} (a/collect-axioms n))
        (str n " rests on Lean's standard axioms only, no sorry"))))

(deftest it-proves-what-answers
  (doseq [[f _ _ jolt-f inputs] conforming]
    (testing (str f)
      (is (= :proved (prove! f (total-script f)))
          "clj_model_total closes the goal the computation leaves")
      (is (rechecked? (str f ".conforms")) "the kernel checks the proof again on its own")
      (is (every? #{"propext" "Quot.sound" "Classical.choice"} (a/collect-axioms (str f ".conforms"))))
      (let [{:keys [counts]} (s/check-model f jolt-f inputs)]
        (is (zero? (:model-bug counts)))))))

(deftest each-every?-refutation-closes-its-branch-alone
  ;; writ-c7d.156, issue #222: each range-level mechanism (`refute-by-pair`, `refute-at-index`,
  ;; `prove-all-from-hyp`, `proved-all-false`) closes its branch with the others turned off, and
  ;; with all of them off the branch is refused
  (let [off (fn [& vs] (zipmap vs (repeat (fn [& _] nil))))
        copy (fn [f] (let [[_ params src] (first (filter #(= f (first %)) conforming))
                           n (symbol (str f "-alone"))]
                       (b/define-modelled! n params 'Bool src this-ns)
                       n))
        pair (copy 't-every-pair)
        at (copy 't-every-at)
        pass (copy 't-every-set-pass-token)
        pass-false (copy 't-every-set-pass-token-false-prop)
        at-idx 't-every-at-idx-alone
        _ (b/define-modelled! at-idx '[v :- (List Bool), i :- Nat] 'Bool
            '(fn [v i]
               (if (and (< 0 i) (< i (count v)) (< (count v) 1000)
                        (every? (fn [k] (or (<= k 0) (v k))) (range (count v)))
                        (not (v i)))
                 (v (count v))
                 true))
            this-ns)
        v-at #'writ.lean.clj-model.total/refute-at-index
        v-pair #'writ.lean.clj-model.total/refute-by-pair
        v-imp #'tr/prove-all-from-hyp
        v-false #'tr/proved-all-false]
    (testing "refute-by-pair"
      (with-redefs-fn (off v-at v-imp v-false)
        #(is (= :proved (prove! pair (total-script pair))))))
    (testing "and with all every?-range mechanisms off, the branch is left"
      (with-redefs-fn (off v-at v-pair v-imp v-false)
        #(assert-total-refused! at-idx "at-idx with all range mechanisms off")))
    (testing "refute-at-index"
      (with-redefs-fn (off v-pair v-imp v-false)
        #(is (= :proved (prove! at-idx (total-script at-idx))))))
    (testing "prove-all-from-hyp (CljM.all_range0_imp)"
      (with-redefs-fn (off v-at v-pair v-false)
        #(do (is (= :proved (prove! at (total-script at))))
             (is (= :proved (prove! pass (total-script pass))))))
      (with-redefs-fn (off v-at v-pair v-imp v-false)
        #(assert-total-refused! pass "pass with all range mechanisms off")))
    (testing "proved-all-false (CljM.all_range0_false_of)"
      (with-redefs-fn (off v-at v-pair v-imp)
        #(is (= :proved (prove! pass-false (total-script pass-false)))))
      (with-redefs-fn (off v-at v-pair v-imp v-false)
        #(assert-total-refused! pass-false "pass-false with all range mechanisms off")))))

;; writ-c7d.156: the walk meets the same goal again on each branch of a split above it, and a
;; condition tried both ways tries the same arithmetic. A tactic that failed on a goal (its type
;; and context) is not run on it again: it only fails again, so the cache skips, never accepts.
(deftest a-tactic-that-failed-on-a-goal-is-not-run-on-it-again
  (let [failed-key #'writ.lean.clj-model.total/failed-key
        run-tactic a/run-tactic
        seen (atom {})
        reruns (atom 0)]
    (with-redefs [a/run-tactic (fn [ps tac]
                                 ;; omega and contradiction run only through the cache
                                 (let [k (when (#{'(omega) '(contradiction)} tac) (failed-key ps (first (:goals ps)) tac))]
                                   (when (and k (= :failed (@seen k))) (swap! reruns inc))
                                   (try (let [r (run-tactic ps tac)] (when k (swap! seen assoc k :ran)) r)
                                        (catch clojure.lang.ExceptionInfo ex
                                          (when k (swap! seen assoc k :failed))
                                          (throw ex)))))]
      (doseq [f0 '[t-every-pair t-every-at t-state-neq]]
        ;; on a copy of the law (the law itself is proved by it-proves-what-answers)
        (let [[_ params src] (first (filter #(= f0 (first %)) conforming))
              f (symbol (str f0 "-once"))]
          (b/define-modelled! f params 'Bool src this-ns)
         (testing (str f)
          (is (= :proved (prove! f (total-script f))))
          (is (some #{:failed} (vals @seen)) "some tactic failed on the way")
          (is (zero? @reruns) "and none was run again on a goal it failed on")))))))

(deftest omega-reads-no-fact-from-these-goals
  ;; omega on them is its fast paths, else its search on the hypotheses alone: omega on False
  (let [no-fact? tt/no-fact-goal?
        env (a/env)
        p (tt/nat-lt (e/fvar 1) (e/fvar 2))
        dec (e/app* (tt/const "Decidable.decide") p (e/fvar 3))
        nat-eq (e/app* (tt/const "Eq" [tt/one]) tt/nat (e/fvar 1) (e/fvar 2))
        ble (e/app* (tt/const "Nat.ble") (e/fvar 1) (e/fvar 2))]
    (is (no-fact? env (tt/eqb dec tt/btrue)) "decide p = true: its frontend bridges no decide")
    (is (no-fact? env (tt/eqb tt/bfalse tt/btrue)))
    (is (not (no-fact? env (tt/eqb ble tt/btrue))) "Nat.ble is bridged to an order")
    (is (not (no-fact? env nat-eq)))
    (is (not (no-fact? env p)))
    (let [int-le (e/app* (tt/const "Int.le") (e/fvar 1) (e/fvar 2))]
      (is (no-fact? env int-le) "Int.le as such: omega reads LE.le")
      (is (no-fact? env (e/app (tt/const "Not") int-le)))
      (is (not (no-fact? env (e/app (tt/const "Not") p)))))))

(deftest subst_vars-is-tried-only-where-it-can-substitute
  (let [var-equation? #'writ.lean.clj-model.total/var-equation?
        env (a/env)
        hyp (fn [id ty] [id {:tag :local :id id :type ty}])
        lt (tt/nat-lt (e/fvar 1) (e/fvar 2))
        len-eq (e/app* (tt/const "Eq" [tt/one]) tt/nat (e/app (tt/const "List.length") (e/fvar 1)) (tt/nat-lit 0))]
    (is (not (var-equation? env (into {} [(hyp 1 tt/nat) (hyp 2 tt/nat) (hyp 3 lt) (hyp 4 len-eq)
                                         (hyp 5 (tt/eqb (e/app (tt/const "Bool.not") (e/fvar 6)) tt/btrue))]))))
    (is (var-equation? env (into {} [(hyp 1 tt/nat) (hyp 3 (e/app* (tt/const "Eq" [tt/one]) tt/nat (e/fvar 1) (tt/nat-lit 0)))])))
    (is (var-equation? env (into {} [(hyp 3 (e/app (e/fvar 7) (e/fvar 1)))]))
        "a hypothesis whose type might reduce to an equation")))

(deftest refute-at-index-tries-only-indices-whose-element-the-path-reads
  ;; writ-c7d.156: fair:initiate-probe stated its every? at 0, then at the token's node it knew
  ;; was 0, and at indices no other hypothesis read, each a case-out that could only fail
  (let [zero-index? tt/zero-index?
        reads-witness? tt/reads-witness?
        cased-at? tt/cased-at?
        hyp (fn [id ty & [nm]] [id (cond-> {:tag :local :id id :type ty} nm (assoc :name (wname/from-string nm)))])
        int-ty (tt/const "Int")
        eq (fn [ty a b] (e/app* (tt/const "Eq" [tt/one]) ty a b))
        cast (fn [x] (e/app* (tt/const "Nat.cast") int-ty (tt/const "instNatCastInt") x))
        int0 (e/app* (tt/const "OfNat.ofNat" [wlvl/zero]) int-ty (e/lit-nat 0) (e/app (tt/const "instOfNat") (e/lit-nat 0)))
        idx (fn [l k] (e/app* (tt/const "CljM.idx") tt/bool-ty l k))
        k (e/fvar 1)
        v (e/fvar 2)]
    (testing "an index the context says is 0"
      (is (zero-index? (into {} [(hyp 1 tt/nat) (hyp 3 (eq int-ty int0 (cast k)))]) k))
      (is (zero-index? (into {} [(hyp 1 tt/nat) (hyp 3 (eq tt/nat k (tt/nat-lit 0)))]) k))
      (is (not (zero-index? (into {} [(hyp 1 tt/nat) (hyp 3 (eq tt/nat k (tt/nat-lit 1)))]) k)))
      (is (not (zero-index? (into {} [(hyp 1 tt/nat)]) (tt/nat-lit 0))) "0 itself is tried"))
    (testing "hq's element read by another hypothesis"
      (let [hq (hyp 4 (tt/eqb (e/app (tt/const "Bool.not") (idx v k)) tt/btrue) "hq")]
        (is (reads-witness? (into {} [hq (hyp 5 (tt/eqb (idx v k) tt/bfalse))])))
        (is (not (reads-witness? (into {} [hq (hyp 5 (tt/eqb (idx v (tt/nat-lit 0)) tt/bfalse))]))))
        (is (reads-witness? (into {} [(hyp 5 (tt/eqb (idx v k) tt/bfalse))])) "no hq: not judged")))
    (testing "an element a case was taken on"
      (is (cased-at? (into {} [(hyp 5 (eq tt/bool-ty (idx v k) tt/btrue))]) k))
      (is (cased-at? (into {} [(hyp 5 (eq tt/bool-ty (idx v (tt/nat-lit 0)) tt/btrue))]) (tt/nat-lit 0)))
      (is (not (cased-at? (into {} [(hyp 5 (eq tt/bool-ty (idx v (tt/nat-lit 0)) tt/btrue))]) k))))))

(deftest it-refuses-what-does-not-answer
  (doseq [[f _ src witness] not-conforming]
    (testing (str f)
      (assert-total-refused! f (str f " via total-script"))
      ;; the default script falls back to splitting every if, which on the others spends the
      ;; whole budget (and several GB) before it gives up: one case is enough to show it
      (when (= 't-branch-throws f)
        (assert-default-script-refused! f (str f " via default script")))
      (is (= :tested (b/status f)))
      ;; the unbounded ones throw only on a vector of 2^31 elements: no witness to run
      (when witness
        (let [{:keys [counts]} (s/check-model f (eval src) [witness])]
          (is (= 1 (:throws counts)) "Clojure throws there, and the model makes no claim"))))))

(deftest an-unfolding-past-its-heartbeats-is-given-up-and-charged
  ;; writ-c7d.90: unfold-op on CljM.eqF of two ewd840-n states (its fuel their sizes, not a
  ;; numeral) reduced the fuel's arithmetic until the law's whole budget was gone
  (let [capped #'writ.lean.clj-model.total/capped
        spin (fn [] (loop [] (config/check-system!) (recur)))
        hb (config/heartbeats-left 100000)]
    (config/with-limits hb nil
      (is (nil? (capped 1000 spin)) "past its own heartbeats it answers nil")
      (is (= :ok (capped 1000 (constantly :ok)))))
    (is (<= 1000 (config/heartbeats-spent hb 100000) 1002) "what it spent is charged")
    (testing "the budget itself running out is thrown on"
      (is (thrown? Exception (config/with-limits (config/heartbeats-left 500) nil (capped 1000 spin)))))))

(deftest an-eqF-it-cannot-compute-fails-as-a-tactic
  ;; writ-c7d.177: `=` of two elements read by index, at a numeral fuel, where neither simp nor
  ;; by-eqF computes it: prove-bind answered nil, which the tactic passed on as its proof state
  (let [f 't-eq-elems]
    (b/define-modelled! f '[v :- (List Bool)] 'Bool '(fn [v] (if (pos? (count v)) (= (nth v 0) (nth v 0)) true)) this-ns)
    (let [r (try (prove! f (total-script f)) (catch Exception ex ex))]
      (is (instance? clojure.lang.ExceptionInfo r) "a tactic error, not a crash or a proof")
      (is (re-find #"clj_model_total: an = it cannot compute" (str (ex-message r)))))))

(deftest a-term-over-bool-parameters-is-decided-at-each-of-their-values
  ;; writ-c7d.172: writ.lean.clj-model.finite's proof, the parameters' recursor with a leaf per
  ;; case, checks in the kernel; a claim false at one of their values, or false where only a
  ;; fact on the path rules that value out and the fact is not there, has no proof
  (proof/install-library!)
  (let [env (a/env)
        [i j h] [910001 910002 910003]
        [c d] [(e/fvar i) (e/fvar j)]
        local (fn [id ty] [id {:tag :local :id id :type ty}])
        lctx (into {} [(local i tt/bool-ty) (local j tt/bool-ty)])
        fact (tt/eqb (e/app* (tt/const "Bool.or") c d) tt/bfalse)
        with-fact (into lctx [(local h fact)])
        not-c (e/app (tt/const "Bool.not") c)
        ;; stmt and its proof pf over the locals ids (their types tys) as closed terms
        closed (fn [ids tys stmt pf]
                 (let [bind (fn [mk t] (reduce (fn [t [id ty]] (mk "x" ty (e/abstract-many t [id]) :default))
                                               t (reverse (map vector ids tys))))]
                   [(bind e/forall' stmt) (bind e/lam pf)]))]
    (testing "c && !c is false at both values of c"
      (let [x (e/app* (tt/const "Bool.and") c not-c)
            pf (fin/decide-proof env lctx x tt/bfalse)]
        (is (some? pf))
        (let [[T v] (closed [i] [tt/bool-ty] (tt/eqb x tt/bfalse) pf)]
          (is (env/verifies? env T v) "the kernel checks it"))
        (is (nil? (fin/decide-proof env lctx x tt/btrue)))))
    (testing "!c is true where c || d is false"
      (let [pf (fin/decide-proof env with-fact not-c tt/btrue)]
        (is (some? pf))
        (let [[T v] (closed [i j h] [tt/bool-ty tt/bool-ty fact] (tt/eqb not-c tt/btrue) pf)]
          (is (env/verifies? env T v) "the kernel checks it, the case c = true eliminated by the fact")))
      (is (nil? (fin/decide-proof env lctx not-c tt/btrue)) "and without the fact there is no proof")
      (is (nil? (fin/decide-proof env with-fact d tt/btrue)) "nor of what the fact makes false"))))

(deftest finite-refute-and-and-unpacked-facts-check-in-the-kernel
  ;; issue #224: fin/refute-proof and fin/goal-proof read conjuncts inside `And` hypotheses and
  ;; refute closed or finite-atom contradictions; satisfiable contexts return nil
  (proof/install-library!)
  (let [env (a/env)
        [i j h] [910101 910102 910103]
        [c d] [(e/fvar i) (e/fvar j)]
        local (fn [id ty] [id {:tag :local :id id :type ty}])
        base (into {} [(local i tt/bool-ty) (local j tt/bool-ty)])
        and-ty (fn [a b] (e/app* (tt/const "And") a b))
        not-d (e/app (tt/const "Bool.not") d)
        goal-ty (tt/eqb tt/bfalse tt/btrue)
        closed (fn [ids tys stmt pf]
                 (let [bind (fn [mk t] (reduce (fn [t [id ty]] (mk "x" ty (e/abstract-many t [id]) :default))
                                               t (reverse (map vector ids tys))))]
                   [(bind e/forall' stmt) (bind e/lam pf)]))]
    (testing "closed contradictory Bool hypothesis"
      (let [bad (tt/eqb (e/app* (tt/const "Bool.and") tt/btrue tt/bfalse) tt/btrue)
            lctx (assoc base h {:tag :local :id h :type bad})
            pf (fin/refute-proof env lctx goal-ty)]
        (is (some? pf))
        (let [[T v] (closed [h] [bad] goal-ty pf)]
          (is (env/verifies? env T v)))))
    (testing "contradictory finite-atom facts packed in And"
      (let [conj-bad (and-ty (tt/eqb (e/app* (tt/const "Bool.or") c d) tt/bfalse)
                             (tt/eqb c tt/btrue))
            lctx (assoc base h {:tag :local :id h :type conj-bad})
            pf (fin/refute-proof env lctx goal-ty)]
        (is (some? pf))
        (let [[T v] (closed [i j h] [tt/bool-ty tt/bool-ty conj-bad] goal-ty pf)]
          (is (env/verifies? env T v)))))
    (testing "satisfiable hypotheses are never refuted"
      (let [sat (and-ty (tt/eqb (e/app* (tt/const "Bool.or") c d) tt/btrue)
                        (tt/eqb c tt/bfalse))
            lctx (assoc base h {:tag :local :id h :type sat})]
        (is (nil? (fin/refute-proof env lctx goal-ty)))))
    (testing "goal-proof reads facts packed in And"
      (let [conj-ok (and-ty (tt/eqb (e/app* (tt/const "Bool.or") c d) tt/bfalse)
                            (tt/eqb c tt/bfalse))
            lctx (assoc base h {:tag :local :id h :type conj-ok})
            gty (tt/eqb (e/app* (tt/const "Bool.and") (e/app (tt/const "Bool.not") c) not-d) tt/btrue)
            pf (fin/goal-proof env lctx gty)]
        (is (some? pf))
        (let [[T v] (closed [i j h] [tt/bool-ty tt/bool-ty conj-ok] gty pf)]
          (is (env/verifies? env T v)))
        (is (nil? (fin/goal-proof env base gty)) "without the And fact there is no proof")))))

(deftest finite-combined-facts-do-not-overflow-long
  ;; 63+ independent Bool atoms have 2^63+ combinations; cases-count must short-circuit past
  ;; max-cases (64) and return nil cleanly without 64-bit integer overflow.
  (proof/install-library!)
  (let [env (a/env)
        n 65
        var-ids (mapv #(+ 920000 %) (range n))
        fact-ids (mapv #(+ 921000 %) (range n))
        fvs (mapv e/fvar var-ids)
        lctx (into {}
                   (concat (map (fn [id] [id {:tag :local :id id :type tt/bool-ty}]) var-ids)
                           (map (fn [fid fv] [fid {:tag :local :id fid :type (tt/eqb fv tt/btrue)}])
                                fact-ids fvs)))
        big-and (reduce (fn [acc fv] (e/app* (tt/const "Bool.and") acc fv)) (first fvs) (rest fvs))
        goal-ty (tt/eqb tt/bfalse tt/btrue)]
    (is (nil? (fin/atoms env lctx big-and)))
    (is (nil? (fin/refute-proof env lctx goal-ty)))
    (is (nil? (fin/goal-proof env lctx (tt/eqb big-and tt/btrue))))))

(deftest structural-chain-subproof-nil-does-not-propagate
  ;; When the left branch of CljM.appendC or Bool.rec is an unsupported chain, the structural
  ;; walker must return nil cleanly without passing nil into the right branch's new-goal/close.
  (proof/install-library!)
  (let [env (a/env)
        unk-id 930001
        cond-id 930002
        unk (e/fvar unk-id)
        cond-v (e/fvar cond-id)
        lctx {unk-id {:tag :local :id unk-id :type tt/V}
              cond-id {:tag :local :id cond-id :type tt/bool-ty}}
        f-fn (e/lam "v" tt/V (e/app* (tt/const "Option.some" [wlvl/zero]) tt/V (e/app (tt/const "CljM.V.vbool") tt/btrue)) :default)
        x-val tt/vnil
        app-chain (e/app* (tt/const "CljM.appendC") unk tt/vnil)
        rec-chain (e/app* (tt/const "Bool.rec" [tt/one]) (e/lam "_" tt/bool-ty tt/V :default) unk tt/vnil cond-v)
        ops {:step! (fn [] nil)
             :new-goal (fn [ps gid ty] (tp/fresh-mvar ps ty (:lctx (tp/current-goal (assoc ps :goals [gid])))))
             :close (fn [ps gid term] (tp/assign-mvar ps gid {:kind :exact :term term}))
             :prove (fn [ps _] ps)
             :capped (fn [_ f] (f))}]
    (doseq [[label chain] [[:appendC app-chain] [:bool-rec rec-chain]]]
      (testing (str "prove-map-truthy on " label " with unsupported left branch")
        (let [ty (tt/eqb (e/app* (tt/const "CljM.mapTruthy") f-fn chain) tt/btrue)
              [ps0 _] (tp/start-proof env ty)
              [ps gid] (tp/fresh-mvar ps0 ty lctx)]
          (is (nil? (deep/prove-map-truthy ops ps gid {:f f-fn :it chain})))))
      (testing (str "prove-isSome-memC on " label " with unsupported left branch")
        (let [ty (tt/eqb (e/app* (tt/const "Option.isSome" [wlvl/zero]) tt/bool-ty (e/app* (tt/const "CljM.memC") x-val chain)) tt/btrue)
              [ps0 _] (tp/start-proof env ty)
              [ps gid] (tp/fresh-mvar ps0 ty lctx)]
          (is (nil? (deep/prove-isSome-memC ops ps gid {:x x-val :it chain}))))))))

(deftest a-closed-goal-is-proved-once-up-to-binder-names
  ;; total_deep's closed goals share total_cache with the goals that have a context: the second
  ;; of two that differ in a binder's name takes the first's proof
  (proof/install-library!)
  (let [env (a/env)
        stmt (fn [b x] (tt/eqb (e/app (e/lam b tt/bool-ty x :default) tt/btrue) tt/btrue))
        proved (atom 0)
        ops {:prove-closed (fn [ps g] (swap! proved inc)
                             (tp/assign-mvar ps g {:kind :exact :term (tt/refl tt/btrue)}))}
        prove (fn [ty] (second (@#'deep/prove-forall-closed ops (first (tp/start-proof env ty)) ty)))]
    (binding [tcache/*proved* (atom {})]
      (let [p1 (prove (stmt "x" (e/bvar 0)))
            p2 (prove (stmt "y" (e/bvar 0)))]
        (is (= p1 p2))
        (is (= 1 @proved))
        (is (env/verifies? env (stmt "y" (e/bvar 0)) p2) "the kernel accepts it for the second"))
      (prove (stmt "x" tt/btrue))
      (is (= 2 @proved) "another goal is proved for itself"))))

(deftest a-tactic-out-of-budget-is-run-again-under-a-larger-one
  ;; what the failure cache keeps must not depend on the heartbeats that were left
  (proof/install-library!)
  (let [run @#'total/run
        ty (e/app* (tt/const "Eq" [tt/one]) tt/nat (tt/nat-lit 2) (tt/nat-lit 2))
        [ps id] (tp/start-proof (a/env) ty)
        try-in (fn [hb] (try (config/with-limits (config/heartbeats-left hb) nil
                               (count (second (run ps id '(omega) true))))
                             (catch clojure.lang.ExceptionInfo ex
                               (if (some config/budget-error? (take-while some? (iterate ex-cause ex))) :budget :failed))))]
    (with-bindings {#'total/*failed* (atom #{})}
      (is (= :budget (try-in 0)))
      (is (empty? @@#'total/*failed*))
      (is (= 0 (try-in 1000000))))))

(defn- assert-tactic-refusal!
  "Assert that `(thunk)` fails with an expected tactic refusal (not budget, recursion-depth,
   out-of-steps, or implementation error)."
  [thunk]
  (let [caught (try (thunk) nil
                    (catch Throwable t t))]
    (is (instance? clojure.lang.ExceptionInfo caught) (str "expected ExceptionInfo, got " (pr-str caught)))
    (when caught
      (let [chain (take-while some? (iterate ex-cause caught))
            msgs (apply str (interpose "; " (map ex-message chain)))]
        (is (not-any? config/budget-error? chain) (str "unexpected budget error: " msgs))
        (is (not-any? #(::total/out-of-steps (ex-data %)) chain) (str "unexpected out-of-steps: " msgs))
        (is (not (re-find #"maxRecDepth|StackOverflow|NullPointer|ArithmeticException" msgs))
            (str "unexpected implementation/recursion error: " msgs))
        (is (some #(and (= :tactic-error (:kind (ex-data %)))
                        (::total/failed (ex-data %)))
                  chain)
            (str "expected structured clj_model_total refusal, got: "
                 (pr-str (mapv (juxt ex-message ex-data) chain))))))))

(deftest deep-conjunction-proves-without-hitting-simp-max-rec-depth
  ;; issue #224: a model whose AST depth exceeds 250 and whose Int parameter keeps it outside
  ;; fin/goal-proof's finite enumeration limit exercises `total_deep`'s structural rules directly;
  ;; a false twin of the same depth is refused cleanly without installing any theorem.
  (let [cs (vec (repeat 90 '(or x (not x))))
        good-src (list 'fn '[n x y]
                       (list 'if (apply list 'and '(or (< n 0) (>= n 0))
                                        '(= 2 (count {:a x :b y}))
                                        '(every? (fn [v] (or (boolean? v) (integer? v))) (conj #{x} n))
                                        cs)
                             true '(throw (ex-info "fail" {}))))
        bad-src (list 'fn '[n x y]
                      (list 'if (apply list 'and '(or (< n 0) (>= n 0))
                                       '(= 2 (count {:a x :b y}))
                                       '(every? (fn [v] (or (boolean? v) (integer? v))) (conj #{x} n))
                                       (conj cs 'x))
                            true '(throw (ex-info "fail" {}))))
        bind-hits (atom 0)
        cached-keys (atom nil)
        orig-bind deep/try-bind-step
        orig-proved tcache/cached-proof]
    (b/define-modelled! 't-deep-and '[n :- Int, x :- Bool, y :- Bool] 'Bool good-src this-ns)
    (b/define-modelled! 't-deep-and-false '[n :- Int, x :- Bool, y :- Bool] 'Bool bad-src this-ns)
    (is (> (proof/max-model-depth (proof/model-unfold 't-deep-and)) 250))
    (is (= '[(clj_model_total)] (b/conformance-script 't-deep-and)))
    (testing "true deep model exercises structural walker rules and kernel-checks with standard axioms"
      (with-redefs [deep/try-bind-step (fn [ops ps gid v]
                                         (let [r (orig-bind ops ps gid v)]
                                           (when r (swap! bind-hits inc))
                                           r))
                    tcache/cached-proof (fn [ps gid]
                                          (when tcache/*proved*
                                            (reset! cached-keys (keys @tcache/*proved*)))
                                          (orig-proved ps gid))]
        (is (= :proved (prove! 't-deep-and []))))
      (is (pos? @bind-hits) "expected total_deep/try-bind-step to execute")
      (is (some #(re-find #"CljM\.mapTruthy" (e/->string %)) @cached-keys)
          "expected by-every-truthy / prove-map-truthy to execute")
      (is (some #(re-find #"CljM\.memC" (e/->string %)) @cached-keys)
          "expected by-conj1-vset / prove-isSome-memC to execute")
      (is (rechecked? "t-deep-and.conforms"))
      (is (every? #{"propext" "Quot.sound" "Classical.choice"}
                  (a/collect-axioms "t-deep-and.conforms"))))
    (testing "false deep twin of the same depth is refused cleanly without installing theorem"
      (assert-tactic-refusal! #(prove! 't-deep-and-false []))
      (is (= :tested (b/status 't-deep-and-false)))
      (is (nil? (lookup "t-deep-and-false.conforms")))
      (is (nil? (lookup "t-deep-and-false.spec"))))))

(deftest deep-dispatch-preserves-option-prod-splits-recursion-and-direct-split
  (let [cs (vec (repeat 90 '(or x (not x))))]
    (testing "deep non-recursive model with Option parameter retains guarded Option split"
      (let [src (list 'fn '[o x]
                      (list 'if (apply list 'and '(or (nil? o) (integer? o)) cs)
                            true '(throw (ex-info "fail" {}))))]
        (b/define-modelled! 't-deep-opt '[o :- (Option Int), x :- Bool] 'Bool src this-ns)
        (let [unfold (proof/model-unfold 't-deep-opt)
              pairs (mapv (fn [[p t]] [p t]) (:pairs (b/info 't-deep-opt)))
              pol (proof/dispatch-policy pairs unfold false)
              script (b/conformance-script 't-deep-opt)]
          (is (> (:depth pol) proof/deep-model-depth))
          (is (:skip-monolithic-simp? pol))
          (is (:prefer-script-over-split? pol))
          (is (= '[(all_goals (try (clj_model_total)))
                   (all_goals (cases o))
                   (all_goals (clj_model_total))]
                 script))
          (is (= :proved (prove! 't-deep-opt [])))
          (is (rechecked? "t-deep-opt.conforms")))))

    (testing "deep non-recursive model with Prod parameter retains guarded Prod split"
      (let [pair-codec (b/value-codec [:tuple [:scalar 'Int "CljM.encInt"] [:scalar 'Int "CljM.encInt"]])
            src (list 'fn '[p x]
                      (list 'if (apply list 'and '(and (vector? p) (= 2 (count p))) cs)
                            true '(throw (ex-info "fail" {}))))]
        (b/define-modelled! 't-deep-prod (vector 'p :- (:ty pair-codec) 'x :- 'Bool) 'Bool src this-ns
                            {:codecs [pair-codec (b/codec 'Bool)]})
        (let [unfold (proof/model-unfold 't-deep-prod)
              pairs (mapv (fn [[p t]] [p t]) (:pairs (b/info 't-deep-prod)))
              pol (proof/dispatch-policy pairs unfold false)
              script (b/conformance-script 't-deep-prod)]
          (is (> (:depth pol) proof/deep-model-depth))
          (is (= '[(all_goals (try (clj_model_total)))
                   (all_goals (cases p))
                   (all_goals (clj_model_total))]
                 script))
          (is (= :proved (prove! 't-deep-prod [])))
          (is (rechecked? "t-deep-prod.conforms")))))

    (testing "deep recursive model preserves recursive eligibility and recursive script"
      (let [src (list 'fn '[xs x]
                      (list 'loop '[ys xs]
                            (list 'if '(empty? ys)
                                  (apply list 'and cs)
                                  '(recur (rest ys)))))]
        (b/define-modelled! 't-deep-rec '[xs :- (List Bool), x :- Bool] 'Bool src this-ns)
        (let [unfold (proof/model-unfold 't-deep-rec)
              pairs (mapv (fn [[p t]] [p t]) (:pairs (b/info 't-deep-rec)))
              pol (proof/dispatch-policy pairs unfold true)
              rec-compute (proof/compute-script pairs unfold true)]
          (is (proof/recursive-model? 't-deep-rec))
          (is (> (proof/max-model-depth unfold) proof/deep-model-depth))
          (is (zero? (:depth pol)))
          (is (not (:skip-monolithic-simp? pol)))
          (is (not (:prefer-script-over-split? pol)))
          (is (not= '[(clj_model_total)] rec-compute))
          (is (some #(= '(cases xs) %) rec-compute)))))

    (testing "check-split-conforms! remains independently usable on deep models"
      (let [src (list 'fn '[x] (apply list 'and cs))]
        (b/define-modelled! 't-deep-direct-split '[x :- Bool] 'Bool src this-ns)
        (is (> (proof/max-model-depth (proof/model-unfold 't-deep-direct-split)) proof/deep-model-depth))
        (is (= :proved (split/check-split-conforms! 't-deep-direct-split)))
        (is (rechecked? "t-deep-direct-split.conforms"))))))

(deftest proof-cache-tracks-transitive-context-dependencies
  ;; issue #222: proof-cache reuse checks the transitive closure of fvars across BOTH goal type
  ;; and zonked proof (through :type and :value/:val), rejecting incompatible definitions,
  ;; missing fvars, and unassigned metavariables while allowing compatible context extensions.
  (let [env (a/env)
        [P-id x-id y-id h-id extra-id] [920001 920002 920003 920004 920005]
        P (e/fvar P-id) x (e/fvar x-id) y (e/fvar y-id) h (e/fvar h-id)
        P-ty (e/forall' "_" tt/nat (e/sort' wlvl/zero) :default)
        goal-Px (e/app P x)
        goal-Py (e/app P y)
        mk-goal (fn [lctx ty]
                  (let [[ps _] (tp/start-proof env (tt/const "True"))]
                    (tp/fresh-mvar ps ty lctx)))
        loc (fn ([id ty] [id {:tag :local :id id :type ty}])
                ([id ty k v] [id {:tag :local :id id :type ty k v}]))
        store! (fn [lctx ty pf]
                 (let [[ps gid] (mk-goal lctx ty)
                       ps' (tp/assign-mvar ps gid {:kind :exact :term pf})]
                   (tcache/remember-proof! ps' gid)
                   ps'))]
    (testing "compatible context extension hits, incompatible :value or :val misses"
      (binding [tcache/*proved* (atom {})]
        (let [base-lctx (into {} [(loc P-id P-ty)
                                  (loc x-id tt/nat :value (tt/nat-lit 1))
                                  (loc h-id goal-Px)])]
          (store! base-lctx goal-Px h)
          (let [ext-lctx (assoc base-lctx extra-id {:tag :local :id extra-id :type tt/bool-ty})
                [ps gid] (mk-goal ext-lctx goal-Px)]
            (is (some? (tcache/cached-proof ps gid)) "compatible context extension hits"))
          (let [val-lctx (into {} [(loc P-id P-ty)
                                   (loc x-id tt/nat :val (tt/nat-lit 1))
                                   (loc h-id goal-Px)])
                [ps gid] (mk-goal val-lctx goal-Px)]
            (is (some? (tcache/cached-proof ps gid)) ":val normalized identically to :value"))
          (let [diff-lctx (into {} [(loc P-id P-ty)
                                    (loc x-id tt/nat :value (tt/nat-lit 2))
                                    (loc h-id goal-Px)])
                [ps gid] (mk-goal diff-lctx goal-Px)]
            (is (nil? (tcache/cached-proof ps gid)) "different :value for x rejects hit"))
          (let [diff-val-lctx (into {} [(loc P-id P-ty)
                                        (loc x-id tt/nat :val (tt/nat-lit 2))
                                        (loc h-id goal-Px)])
                [ps gid] (mk-goal diff-val-lctx goal-Px)]
            (is (nil? (tcache/cached-proof ps gid)) "different :val for x rejects hit"))
          (let [abstract-lctx (into {} [(loc P-id P-ty)
                                        (loc x-id tt/nat)
                                        (loc h-id goal-Px)])
                [ps gid] (mk-goal abstract-lctx goal-Px)]
            (is (nil? (tcache/cached-proof ps gid)) "abstract x vs defined x rejects hit")))))
    (testing "transitive decl dependencies (h -> y -> x) and goal-only fvars"
      (binding [tcache/*proved* (atom {})]
        (let [lctx1 (into {} [(loc P-id P-ty)
                              (loc x-id tt/nat :value (tt/nat-lit 1))
                              (loc y-id tt/nat :value x)
                              (loc h-id goal-Py)])
              lctx2 (into {} [(loc P-id P-ty)
                              (loc x-id tt/nat :value (tt/nat-lit 2))
                              (loc y-id tt/nat :value x)
                              (loc h-id goal-Py)])]
          (store! lctx1 goal-Py h)
          (let [[ps1 g1] (mk-goal lctx1 goal-Py)
                [ps2 g2] (mk-goal lctx2 goal-Py)]
            (is (some? (tcache/cached-proof ps1 g1)))
            (is (nil? (tcache/cached-proof ps2 g2)) "changed transitive dep x rejects hit"))))
      (binding [tcache/*proved* (atom {})]
        (let [lctx1 (into {} [(loc P-id P-ty :value (e/lam "_" tt/nat (tt/const "True") :default))
                              (loc x-id tt/nat :value (tt/nat-lit 1))])
              lctx2 (into {} [(loc P-id P-ty :value (e/lam "_" tt/nat (tt/const "True") :default))
                              (loc x-id tt/nat :value (tt/nat-lit 2))])]
          (store! lctx1 goal-Px (tt/const "True.intro"))
          (let [[ps1 g1] (mk-goal lctx1 goal-Px)
                [ps2 g2] (mk-goal lctx2 goal-Px)]
            (is (some? (tcache/cached-proof ps1 g1)))
            (is (nil? (tcache/cached-proof ps2 g2)) "goal-type fvar x not in proof is tracked")))))
    (testing "missing fvars and unassigned metavariables are rejected on store and lookup"
      (binding [tcache/*proved* (atom {})]
        ;; missing x referenced transitively by h : P x
        (let [missing-lctx (into {} [(loc P-id P-ty) (loc h-id goal-Px)])]
          (store! missing-lctx goal-Px h)
          (is (empty? @tcache/*proved*) "missing transitive fvar prevents caching"))
        ;; unassigned mvar in transitive decl :value prevents caching
        (let [[ps0 _] (tp/start-proof env (tt/const "True"))
              [ps1 mid] (tp/fresh-mvar ps0 tt/nat {})
              mv (e/mvar mid)
              mvar-lctx (into {} [(loc P-id P-ty) (loc x-id tt/nat :value mv) (loc h-id goal-Px)])
              [ps gid] (tp/fresh-mvar ps1 goal-Px mvar-lctx)
              ps' (tp/assign-mvar ps gid {:kind :exact :term h})]
          (tcache/remember-proof! ps' gid)
          (is (empty? @tcache/*proved*) "unassigned mvar in dep decl prevents caching"))
        ;; valid cache entry still rejects lookup when target lctx has missing fvar or mvar dep
        (let [good-lctx (into {} [(loc P-id P-ty) (loc x-id tt/nat) (loc h-id goal-Px)])]
          (store! good-lctx goal-Px h)
          (is (= 1 (count (get @tcache/*proved* goal-Px))))
          (let [[ps-miss g-miss] (mk-goal (dissoc good-lctx x-id) goal-Px)]
            (is (nil? (tcache/cached-proof ps-miss g-miss)) "missing dep at lookup rejects hit"))
          (let [[ps0 _] (tp/start-proof env (tt/const "True"))
                [ps1 mid] (tp/fresh-mvar ps0 tt/nat {})
                mvar-lctx (assoc good-lctx x-id {:tag :local :id x-id :type tt/nat :value (e/mvar mid)})
                [ps-mv g-mv] (tp/fresh-mvar ps1 goal-Px mvar-lctx)]
            (is (nil? (tcache/cached-proof ps-mv g-mv)) "unassigned mvar in target dep rejects hit")))))))
