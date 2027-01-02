(ns writ.lean.clj-model-laws-test
  "writ's laws taken to the kernel: a law as a goal about the Clojure model
  (writ.lean.clj-model.laws), proved by the model's script and checked by writ.kernel; the
  check's :kernel option; and the bundle's kernel evidence, checked again by
  writ.bundle.kernel and refused when tampered with."
  (:require [clojure.data.json :as json]
            [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.bundle :as bundle]
            [writ.canonical :as canonical]
            [writ.hash]
            [writ.lean.clj-model.boundary]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.clj-model.split :as split]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.reachable :as rch]
            [writ.lean.state :as state]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec-demo.kernel-consts]
            [writ.spec-demo.kernel-laws]
            [writ.spec-demo.kernel-rec-lit]
            [writ.spec-demo.kernel-tagged]
            [writ.spec-demo.kernel-trees]
            [writ.spec-demo.kernel-throws]
            [writ.spec-demo.kernel-unreadable]
            [writ.spec-demo.ewd840-open]
            [writ.spec-demo.family-nan-spec]
            [writ.spec-demo.ref]))

(use-fixtures :once core-support/isolated-session)

(def ^:private K 'writ.spec-demo.kernel-laws)
(defn- f [s] (symbol (str K) (str s)))

(def ^:private budget
  "These tests are about verdicts, not speed. The budget is wall-clock time, and CI's runners
   are two to three times slower than a laptop, so the default 60 s would make a verdict depend
   on the machine. A-law-past-its-budget-is-not-checked still checks the budget itself."
  {})

(defn- check [law prop & [tenv opts]]
  (kl/ensure-session!)
  (kl/check-law K law prop (or tenv {}) (merge budget opts)))

;; ── Types and forms ─────────────────────────────────────────────────────────────────────

(defn- refusal [prop & [tenv]]
  (try (kl/law-fn prop (or tenv {})) nil
       (catch clojure.lang.ExceptionInfo ex [(:writ.lean.clj-model.laws/reason (ex-data ex)) (ex-message ex)])))

(deftest a-law-becomes-one-fn-per-representation
  (testing "a list is a vector, a list, a lazy seq or nil, as writ draws it"
    (let [fs (kl/law-fn '(forall [xs (List Nat)] (= (count xs) (count xs))) {})]
      (is (= 4 (count fs)))
      (is (= [1 1 1 0] (map (comp count :codecs) fs)))))
  (testing "a record's optional field is absent, nil or a value"
    (is (= 3 (count (kl/law-fn '(forall [r {:a Nat :b (Opt Int)}] (= r r)) {})))))
  (testing "a tagged data type, one case per constructor; a refinement, its base and predicate"
    (is (= 2 (count (kl/law-fn '(forall [s Shape] (= s s))
                               {'Shape {:ctors {'circle {:fields ['Nat]} 'rect {:fields ['Nat 'Nat]}} :params []}}))))
    (let [[g] (kl/law-fn '(forall [x Small] (< x 9))
                         {:writ.spec/refines {'Small {:var 'x :base 'Int :pred '(< -5 x 5)}}})]
      (is (str/includes? (pr-str (:fn g)) "(< -5 x 5)"))))
  (testing "what the route does not take"
    (is (= :out-of-scope (first (refusal '(forall [x Nat] (exists [y Nat] (= x y)))))))
    (is (nil? (refusal '(forall [g (-> Nat Nat)] (= g g)))) "a forall over fns is taken")
    (is (= :unsupported-type (first (refusal '(forall [a (Opt (Opt (Opt Nat))), b (List Nat), c (List Int)] (= a a))))))
    (is (= :unsupported-type (first (refusal '(forall [m (Map Double Int)] (= m m)))))
        "a map keyed by doubles: no kernel equality of its keys keeps them distinct as Jolt does")
    (is (= :unsupported-type (first (refusal '(forall [s (Set (Vec Int))] (= s s))))))
    (is (= :unsupported-type (first (refusal '(forall [t Rose] (= t t))
                                             {'Rose {:ctors {'rose {:fields ['Int '(List Rose)]}} :params []}})))
        "a data type recursive through another type")
    (is (nil? (refusal '(forall [n BuiltInt] (= n n))
                       {:writ.spec/refines {'BuiltInt {:var 'n :base 'Int :pred '(<= 0 n) :build 'mk}}}))
        "a refinement with a :build fn over scalar Int base is quantified soundly over all Base values meeting :pred")
    (is (= :unsupported-type (first (refusal '(forall [r Built] (= r r))
                                             {:writ.spec/refines {'Built {:var 'r :base '{:a Int} :pred '(map? r) :build 'mk}}})))
        "a :build refinement over a record/map whose builder does not resolve/translate cleanly is refused")
    (is (= :unsupported-type (first (refusal '(forall [r BuiltF] (= r r))
                                             {:writ.spec/refines {'BuiltF {:var 'r :base '{:a Double} :pred '(map? r) :build 'mk}}})))
        "a :build refinement whose base mentions Double is still refused")
    (is (= :unsupported-type (first (refusal '(forall [m Nicked] (= m m))
                                             {:writ.spec/refines {'Nicked {:var 'm :base '{:a Int :b (Opt Int)}
                                                                           :pred '(nil? (:b m))}}})))
        "a refinement that pins an optional field: writ assocs it, last, out of key order"))
  (testing "pinning a field that is always there keeps the key order: it is taken"
    (is (= 3 (count (kl/law-fn '(forall [m Fresh] (= m m))
                               {:writ.spec/refines {'Fresh {:var 'm :base '{:a Int :b (Opt Int)}
                                                            :pred '(zero? (:a m))}}}))))))

(deftest compound-values-have-one-parameter
  (doseq [[t n] '[[(Map Keyword Int) 1] [(Set Int) 1] [(Index :id {:id Int :name String}) 1] [Double 1] [Any 1]
                  [(List {:id Nat :tag Keyword}) 4] [(Vec (Tuple Int String)) 1] [(List (List Int)) 4]
                  [Tree 1] [{:a (Opt Int) :b (Opt Int) :c (Opt Int) :d (Opt Int) :e (Opt Int) :f (Opt Int) :g (Opt Int)
                            :h (Opt Int) :i (Opt Int)} 1]]]
    (let [fs (kl/law-fn (list 'forall ['x t] '(= x x))
                        {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}})]
      (is (= n (count fs)) (pr-str t))
      (is (every? #(<= (count (:codecs %)) 1) fs) (pr-str t))))
  (testing "a record of 9+ keys with few cases is read as a smaller one: its fields, then its other entries (writ-c7d.134)"
    (let [fs (kl/law-fn '(forall [x {:a Int :b Int :c Int :d Int :e Int :f Int :g Int :h Int :i Int}] (= x x)) {})]
      (is (= 1 (count fs)))
      (is (= 10 (count (:codecs (first fs)))))))
  (testing "a refinement inside a collection is a hypothesis over its elements"
    (let [[g] (kl/law-fn '(forall [xs (Vec Small)] (= xs xs))
                         {:writ.spec/refines {'Small {:var 'x :base 'Int :pred '(< -5 x 5)}}})]
      (is (str/includes? (pr-str (:fn g)) "every?")))))

(defn- record-encoder-size
  "The printed size of the encoder writ defines for an open record of n optional Int fields."
  [n]
  (let [forms (atom [])
        t (into (sorted-map) (for [i (range n)] [(keyword (str "k" i)) '(Opt Int)]))]
    (with-redefs [writ.lean.clj-model.boundary/define-codec! (fn [_ fs] (swap! forms into fs))]
      (kl/law-fn (list 'forall ['x t] '(= x x)) {}))
    (count (pr-str (last @forms)))))

(deftest a-record-of-optional-fields-has-an-encoder-linear-in-its-fields
  (testing "each optional field names the entries after it once, not once per branch of its match,
            so the encoder of a record of 9 optional fields is not 2^9 copies of its tail"
    (let [a (record-encoder-size 9) b (record-encoder-size 12)]
      (is (< b (* 2 a)) (str a " then " b)))))

;; ── Checking a law ──────────────────────────────────────────────────────────────────────

(deftest small-laws-are-kernel-checked
  (doseq [[law prop tenv] [['commutes (list 'forall '[a Nat, b Nat] (list '= (list (f 'add) 'a 'b) (list (f 'add) 'b 'a)))]
                           ['in-range (list 'forall '[x Int, lo Int, hi Int]
                                            (list '=> '(<= lo hi) (list '<= 'lo (list (f 'clamp) 'x 'lo 'hi) 'hi)))]
                           ['count-kept (list 'forall '[xs (List Nat)] (list '= (list 'count (list (f 'double-all) 'xs)) '(count xs)))]
                           ['a-string (list 'forall '[r {:name String :n Nat}] (list 'string? (list (f 'label) 'r)))]
                           ['an-area (list 'forall '[s Shape] (list '<= 0 (list (f 'shape-area) 's)))
                            {'Shape {:ctors {'circle {:fields ['Nat]} 'rect {:fields ['Nat 'Nat]}} :params []}}]
                           ['keyword-kept '(forall [k Keyword, xs (Vec Int)] (and (keyword? k) (vector? xs)))]
                           ['small (list 'forall '[x Small] (list '< (list (f 'add) 'x 'x) 10))
                            {:writ.spec/refines {'Small {:var 'x :base 'Int :pred '(< -5 x 5)}}}]
                           ['a-map '(forall [m (Map Keyword Int)] (map? m))]
                           ['a-set '(forall [s (Set Int)] (set? s))]
                           ['a-double '(forall [d Double] (number? d))]
                           ['records (list 'forall '[xs (List {:id Nat :tag Keyword})]
                                           '(= (count xs) (count (map :id xs))))]
                           ['a-tree '(forall [t Tree] (keyword? (first t)))
                            {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}}]
                           ['any '(forall [x Any] (or (nil? x) (some? x)))]
                           ['any-kind '(forall [x Any] (=> (keyword? x) (not (map? x))))]]]
    (let [r (check law prop tenv)]
      (is (= :checked (:kernel r)) (str law " " (:reason r) " " (:detail r)))
      (is (every? #{"propext" "Quot.sound" "Classical.choice"} (:axioms r)) (str law)))))

;; writ-c7d.133: a check's session started from a base that kept every op lemma an earlier check
;; made, simp set and all, so later checks slowed down and their heartbeats depended on what
;; ran before them
(deftest a-check-starts-from-the-base-as-built
  (let [opts {:seed 42 :adequacy false :cache false :kernel {}}
        beats (fn [r] (into (sorted-map)
                            (keep (fn [l] (when-let [h (get-in l [:kernel :heartbeats])]
                                            [(str (:law l)) [(get-in l [:kernel :status]) h]])))
                            (:laws r)))
        _ (spec/check 'writ.spec-demo.family-nan-spec opts)
        base @@#'kl/base-env
        alone (beats (spec/check 'writ.spec-demo.family-nan-spec opts))
        _ (spec/check 'writ.spec-demo.kernel-laws-spec opts)
        after (beats (spec/check 'writ.spec-demo.family-nan-spec opts))]
    (is (identical? base @@#'kl/base-env) "no check changes the base")
    (is (seq alone))
    (is (= alone after) "a law's verdict and heartbeats are the same after other specs' checks")))

(deftest a-law-over-doubles-alone-finds-its-codec
  ;; CljM.encFloat is one of the codecs installed on first use of a compound type: a session's
  ;; first law over a Double alone used to fail with "Unknown constant: CljM.encFloat"
  (kl/ensure-session!)
  (let [saved @state/lean-env]
    (try
      (reset! state/lean-env @@#'kl/base-env)
      (is (= :checked (:kernel (kl/check-law K 'a-double-alone '(forall [d Double] (number? d)) {} budget))))
      (finally (reset! state/lean-env saved)))))

(deftest family-laws-stated-with-same-are-kernel-checked
  ;; writ-c7d.112: the model's same (CljM.sameV) takes a NaN to be itself, so a family law
  ;; over a Double!, compared with same, is kernel-checked
  (let [r (spec/check 'writ.spec-demo.family-nan-spec {:seed 42 :adequacy false :cache false :kernel {}})]
    (doseq [n '[semigroup:pick:associative idempotent:keep-it inverse:unbox:box]
            :let [l (first (filter #(= n (:law %)) (:laws r)))]]
      (is (= :kernel-checked (get-in l [:kernel :status])) (str n " " (pr-str (:kernel l)))))))

(deftest a-law-that-does-not-hold-is-not-checked
  (let [r (check 'wrong (list 'forall '[a Nat] (list '= (list (f 'add) 'a 1) 'a)))]
    (is (= :not-checked (:kernel r)))
    (is (= :script-failed (:reason r))))
  (testing "a value of Any is any value: nil, a record, a NaN (writ-c7d.124)"
    (doseq [prop '[(forall [x Any] (some? x))
                   (forall [x Any] (not (record? x)))
                   (forall [x Any] (=> (number? x) (= x x)))
                   (forall [x Any] (=> (map? x) (= x (into {} x))))]]
      (is (= :not-checked (:kernel (check 'any-wrong prop {}))) (pr-str prop)))))

(deftest a-closed-law-is-decided-by-the-kernel-alone
  (testing "a closed law that holds: one theorem, conforms, by Eq.refl"
    (let [r (check 'closed-true (list '= (list (f 'add) 2 3) 5))]
      (is (= :checked (:kernel r)) (pr-str r))
      (is (= 1 (count (:theorems r))))))
  (testing "a closed law that does not hold is not checked"
    (let [r (check 'closed-false (list '= (list (f 'add) 2 3) 6))]
      (is (= :not-checked (:kernel r)))
      (is (= :script-failed (:reason r))))))

(deftest quot-rounds-toward-zero-as-jolt-does
  ;; writ-c7d.158: CljM.quot is Int.tdiv; Long/MIN_VALUE by -1 promotes to a BigInt on Jolt
  (is (= [-3 3 9223372036854775808N] [(quot -7 2) (quot -7 -2) (quot Long/MIN_VALUE -1)]) "Jolt's answers")
  (doseq [p '[(= (quot -7 2) -3) (= (quot 7 -2) -3) (= (quot -7 -2) 3)
              (= (quot -9223372036854775808 -1) (inc 9223372036854775807))]]
    (is (= :checked (:kernel (check 'quot-true p))) (pr-str p)))
  (testing "traps: floor rounding, a wrapped overflow, a zero divisor, a double"
    (doseq [p '[(= (quot -7 2) -4) (= (quot 7 -2) -4)
                (= (quot -9223372036854775808 -1) -9223372036854775808)
                (= (quot 7 0) 0) (= (quot 7.5 2) 3.0)]]
      (is (= :not-checked (:kernel (check 'quot-false p))) (pr-str p)))))

(deftest a-set-literal-with-computed-elements-is-checked
  ;; writ-c7d.135: #{b (inc b)} is CljM.setLit, no claim when two elements are equal (Jolt
  ;; throws Duplicate key) and no order claimed
  (is (thrown? Exception (let [b 1 c 1] #{b c})))
  (doseq [p '[(forall [b Int] (= 2 (count #{b (inc b)})))
              (forall [b Int] (contains? #{b (inc b)} b))
              (forall [b Int] (= #{b (inc b)} (hash-set (inc b) b)))
              (forall [b Int, c Int] (=> (not= b c) (= 2 (count #{b c}))))]]
    (is (= :checked (:kernel (check 'set-lit p))) (pr-str p)))
  (testing "traps: a wrong count, an order, a member it lacks, equal elements"
    (doseq [p '[(forall [b Int] (= 1 (count #{b (inc b)})))
                (forall [b Int] (= b (first #{b (inc b)})))
                (forall [b Int] (contains? #{b (inc b)} (+ b 2)))
                (forall [b Int, c Int] (= 2 (count #{b c})))]]
      (is (= :not-checked (:kernel (check 'set-lit-false p))) (pr-str p)))))

(def shared-r
  "A shared value, as the model checker's reachable set is (writ.spec.model-states)."
  [[0 1 2] [3 4]])
(alter-meta! #'shared-r assoc :writ.lean.clj-model.literal/shared true)

(deftest a-shared-value-is-one-constant-the-laws-read
  (let [q 'writ.lean.clj-model-laws-test/shared-r
        r1 (check 'shared-1 (list '= 4 (list 'nth (list 'nth q 1) 1)))
        r2 (check 'shared-2 (list 'every? 'int? (list 'nth q 0)))
        r3 (check 'shared-3 (list '= 5 (list 'nth (list 'nth q 1) 1)))]
    (is (= [:checked :checked :not-checked] (map :kernel [r1 r2 r3])))
    (testing "the value is a constant of its own, defined once"
      (is (= 1 (count (filter #(re-matches #"CljM\.lit\.[0-9a-f]+" (str (:name %))) (env/all-constants (writ.lean.core/env)))))))))

(deftest a-law-past-its-budget-is-not-checked
  (let [r (check 'slow (list 'forall '[xs (List Nat)] (list '= (list 'count (list (f 'double-all) 'xs)) '(count xs)))
                 {} {:max-heartbeats 1})]
    (is (= [:not-checked :budget] [(:kernel r) (:reason r)]))))

(deftest a-law's-heartbeats-are-the-same-on-every-run
  ;; writ-49w: the budget is counted, so the verdict at its margin does not depend on the
  ;; machine or its load; and each check runs in a session of its own, from the same base
  (let [law (list 'forall '[a Nat, b Nat] (list '= (list (f 'add) 'a 'b) (list (f 'add) 'b 'a)))
        run (fn [opts] (:kernel (first (:results (kl/check-laws K [{:law 'add-commutes :status :proved :prop law}]
                                                                 {} opts)))))
        runs (repeatedly 2 #(run budget))
        beats (map :heartbeats runs)]
    (is (every? #(= :kernel-checked (:status %)) runs) (pr-str runs))
    (is (pos? (first beats)))
    (is (apply = beats) (pr-str beats))
    (testing "a budget of exactly those checks it, one fewer does not"
      (let [n (first beats)]
        (is (= :kernel-checked (:status (run {:max-heartbeats n}))))
        (is (= [:not-checked :budget] ((juxt :status :reason) (run {:max-heartbeats (dec n)}))))))))

(deftest the-safety-stop-is-not-the-budget
  (let [r (check 'slow (list 'forall '[xs (List Nat)] (list '= (list 'count (list (f 'double-all) 'xs)) '(count xs)))
                 {} {:timeout-ms 1})]
    (is (= [:not-checked :timeout] [(:kernel r) (:reason r)]) (pr-str r))))

(deftest a-law's-charged-time-is-reported-apart-from-work-off-the-clock
  ;; writ-c7d.71: :ms is wall time; :charged-ms leaves out work off the clock (the model's
  ;; shared lemmas), so a law's time reads against its budget
  (let [law-fn @#'kl/law-fn
        r (with-redefs [kl/law-fn (fn [& args] (config/off-the-clock #(Thread/sleep 400)) (apply law-fn args))]
            (check 'closed-true-off-clock (list '= (list (f 'add) 2 3) 5)))]
    (is (= :checked (:kernel r)) (pr-str r))
    (is (integer? (:charged-ms r)) (pr-str r))
    (is (>= (- (:ms r) (:charged-ms r)) 400) (pr-str r))))

(deftest a-failure-before-the-proof-is-an-error-not-a-script-failure
  (let [r (do (kl/ensure-session!)
              (kl/check-law 'writ.spec-demo.no-such-spec 'missing '(forall [x Nat] (= x x)) {} {}))]
    (is (= :not-checked (:kernel r)))
    (is (= :error (:reason r)) (pr-str r))))

(deftest a-source-file-that-does-not-read-is-an-error-not-a-truncation
  (testing "every fn of a file the reader stops in is an :error naming the file and line,
            the ones read before the bad form included (a later one could redefine them)"
    (doseq [fname '[after before]]
      (let [r (do (kl/ensure-session!)
                  (kl/check-law 'writ.spec-demo.kernel-unreadable 'law
                                (list 'forall '[x Nat] (list '= (list (symbol "writ.spec-demo.kernel-unreadable" (str fname)) 'x)
                                                             (list (symbol "writ.spec-demo.kernel-unreadable" (str fname)) 'x)))
                                {} {}))]
        (is (= [:not-checked :error] [(:kernel r) (:reason r)]) (pr-str fname r))
        (is (str/includes? (str (:detail r)) "kernel_unreadable.clj") (:detail r))
        (is (str/includes? (str (:detail r)) "line 8") (:detail r))))))

(deftest a-changed-source-is-read-again
  (testing "a fn modelled once is modelled from its source as it is now, not as first read"
    (let [prop '(forall [x Nat] (= (writ.spec-demo.kernel-unreadable/before x) (+ x 1)))
          ns-forms @#'writ.lean.clj-model.sources/ns-forms
          defn-form (fn [body] {'before (list 'defn 'before '[n] body)})]
      (kl/ensure-session!)
      (try
        (swap! ns-forms assoc 'writ.spec-demo.kernel-unreadable (defn-form '(+ n 1)))
        (is (= :checked (:kernel (kl/check-law 'writ.spec-demo.kernel-unreadable 'law prop {} budget))))
        (swap! ns-forms assoc 'writ.spec-demo.kernel-unreadable (defn-form '(+ n 2)))
        (is (not= :checked (:kernel (kl/check-law 'writ.spec-demo.kernel-unreadable 'law prop {} budget))))
        (finally (kl/forget-sources!))))))

(deftest a-changed-callee-is-modelled-again-for-its-callers
  (testing "a fn modelled once is modelled again when a fn it calls changes"
    (let [KC 'writ.spec-demo.kernel-consts
          prop '(forall [x Nat] (= 4 (writ.spec-demo.kernel-consts/twice-rate :b)))
          ns-forms @#'writ.lean.clj-model.sources/ns-forms]
      (kl/ensure-session!)
      (try
        (kl/forget-sources!)
        (is (= :checked (:kernel (kl/check-law KC 'law prop {} budget))))
        (swap! ns-forms update KC assoc 'rate '(defn rate [k] 7))
        (is (not= :checked (:kernel (kl/check-law KC 'law prop {} budget))))
        (testing "and a source changed back is modelled again under a name not used before"
          (kl/forget-sources!)
          (is (= :checked (:kernel (kl/check-law KC 'law prop {} budget)))))
        (finally (kl/forget-sources!))))))

(deftest a-fn-with-no-source-is-refused-not-assumed
  ;; writ.spec/closed? is modelled by its definition now (writ-c7d.90); record-of? is not
  (let [r (check 'opaque '(forall [x Nat] (= (writ.spec/record-of? x #{}) x)))]
    (is (= :not-checked (:kernel r)))
    (is (= :unsupported-form (:reason r)))))

(deftest a-tagged-vector-is-read-back-by-its-caller
  (let [KT 'writ.spec-demo.kernel-tagged
        check-kt (fn [prop] (kl/ensure-session!) (kl/check-law KT 'law prop {} budget))]
    (doseq [prop '[(forall [x Int] (= x (:a (nth (writ.spec-demo.kernel-tagged/mk x) 1))))
                   (forall [x Int] (= x (writ.spec-demo.kernel-tagged/by-nth x)))
                   (forall [x Int] (= :ok (writ.spec-demo.kernel-tagged/by-first x)))
                   (forall [x Int] (= x (let [[_ v] (writ.spec-demo.kernel-tagged/mk x)] (:a v))))
                   (forall [x Int] (= [:ok x] (writ.spec-demo.kernel-tagged/by-destructure x)))
                   (forall [x Int] (= [:ok {:a x}] (writ.spec-demo.kernel-tagged/mk x)))
                   (forall [x Int] (let [r (writ.spec-demo.kernel-tagged/hold x)]
                                     (if (= :held (first r)) (= x (:seat (nth r 1))) true)))]]
      (let [r (check-kt prop)]
        (is (= :checked (:kernel r)) (str prop " " (:reason r) " " (:detail r)))))
    (testing "a vector that differs is still not equal"
      (is (not= :checked (:kernel (check-kt '(forall [x Int] (= [:ok x] [:ok (inc x)])))))))))

(deftest a-def-of-constant-data-is-modelled-as-its-value
  (let [KC 'writ.spec-demo.kernel-consts
        check-kc (fn [prop] (kl/ensure-session!) (kl/check-law KC 'law prop {} budget))]
    (testing "a map and a set the code writes out, read through a fn"
      (is (= :checked (:kernel (check-kc '(forall [x Nat] (= 2 (writ.spec-demo.kernel-consts/rate :b)))))))
      (is (= :checked (:kernel (check-kc '(forall [d Nat] (= (writ.spec-demo.kernel-consts/open? d)
                                                             (contains? #{1 2 3} d))))))))
    (testing "a def computed by code is the data it loaded, while its source computes that still"
      (is (= :checked (:kernel (check-kc '(forall [x Nat] (= 1 (writ.spec-demo.kernel-consts/via-computed :a)))))))
      (is (not= :checked (:kernel (check-kc '(forall [x Nat] (= 2 (writ.spec-demo.kernel-consts/via-computed :a)))))))
      (let [ns-forms @#'writ.lean.clj-model.sources/ns-forms]
        (try
          (kl/forget-sources!)
          (check-kc '(forall [x Nat] (= 1 (writ.spec-demo.kernel-consts/via-computed :a))))
          (swap! ns-forms update KC assoc 'computed '(def ^:private computed (into {} [[:a 3]])))
          (is (= :unsupported-form (:reason (check-kc '(forall [x Nat] (= 1 (writ.spec-demo.kernel-consts/via-computed :a)))))))
          (finally (kl/forget-sources!))))
      (testing "and a def whose value is no data is not read"
        (is (= :unsupported-form (:reason (check-kc '(forall [x Nat] (= 1 (writ.spec-demo.kernel-consts/via-fn :a)))))))))
    (testing "a constant whose source is not the value loaded is refused, not modelled from either"
      (let [ns-forms @#'writ.lean.clj-model.sources/ns-forms]
        (try
          (kl/forget-sources!)
          (check-kc '(forall [x Nat] (= 2 (writ.spec-demo.kernel-consts/rate :b))))
          (swap! ns-forms update KC assoc 'rates '(def ^:private rates {:a 1 :b 3}))
          (is (not= :checked (:kernel (kl/check-law KC 'law '(forall [x Nat] (= 2 (writ.spec-demo.kernel-consts/rate :b)))
                                                    {} budget))))
          (finally (kl/forget-sources!)))))))

(deftest recursion-over-a-recursive-data-value-is-not-run
  (testing "the recursion templates read lists: the script is not run on a recursive data
            value (it unfolded the encoding until the heap ran out)"
    (let [r (check 'depth (list 'forall '[t Tree] '(<= 0 (writ.spec-demo.kernel-trees/depth t)))
                   {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}})]
      (is (= [:not-checked :script-failed] [(:kernel r) (:reason r)]) (pr-str r))
      (is (re-find #"recursive data" (str (:detail r))))
      (is (< (:ms r) 30000)))))

(def ^:private tree-tenv {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}})

(def ^:private small-budget
  "A budget of about a second, in heartbeats: well short of the 96,000 the script spends
   before it fails on the tree depth, the law these tests stop."
  20000)

(deftest recursion-over-a-recursive-data-value-stops-at-its-budget
  (testing "the script run on a recursive data value, its refusal skipped (writ-ofz: it unfolded
            the encoding past a 60 s budget until the heap ran out): it stops at the budget,
            not checked, and leaves no declaration behind"
    (kl/ensure-session!)
    (let [before @state/lean-env
          r (with-redefs-fn {#'kl/refuse-recursive-data! (fn [_] nil)}
              #(kl/check-law K 'depth (list 'forall '[t Tree] '(<= 0 (writ.spec-demo.kernel-trees/depth t)))
                             tree-tenv {:max-heartbeats small-budget}))]
      (is (= :not-checked (:kernel r)) (pr-str r))
      (is (= :budget (:reason r)) (pr-str r))
      (is (< (:heartbeats r) (+ small-budget 1000)) (pr-str r))
      (is (identical? before @state/lean-env) "a check stopped by its budget adds nothing"))))

(deftest a-failure-after-work-off-the-clock-is-not-the-budget
  (testing "work off the clock spends no heartbeats and moves the deadline on: a law that
            fails after it, inside its limits once that work is not charged, fails for its own
            reason, not :budget or :timeout"
    (kl/ensure-session!)
    (let [r (with-redefs-fn {#'split/check-split-conforms!
                             (fn [& _]
                               (config/off-the-clock #(do (Thread/sleep 1500)
                                                          (dotimes [_ 100000] (config/check-system!))))
                               (throw (ex-info "the decision failed" {})))
                             #'writ.lean.clj-model.boundary/prove-conforms!
                             (fn [& _] (throw (ex-info "the script failed" {})))}
              #(kl/check-law K 'law '(forall [x Int] (= x x)) {} {:max-heartbeats 50000 :timeout-ms 1000}))]
      (is (= :not-checked (:kernel r)) (pr-str r))
      (is (not (#{:budget :timeout} (:reason r))) (pr-str r))
      (is (< (:heartbeats r) 50000) (pr-str r)))))

(defn- declared? [s] (some? (env/lookup @state/lean-env (name/from-string s))))

(defn- law-alongside-build
  "Run law (a fn) over the tree depth, its script's refusal of recursive data skipped, and
   build (a fn) on a thread of its own while the law is half way: its model declared, its
   script not yet run. [the law's outcome, the build's (:ok or the exception), the law model's
   name, was it declared where the law ran]."
  [law build]
  (let [midway (promise)
        done (promise)
        seen (atom nil)
        fb (future (try (deref midway 60000 nil) (build) :ok
                        (catch Throwable t t)
                        (finally (deliver done true))))
        r (with-redefs-fn {#'kl/refuse-recursive-data!
                           (fn [n]
                             (when-not @seen (reset! seen [(str n ".clj") (declared? (str n ".clj"))]))
                             (deliver midway true)
                             (deref done 60000 nil)
                             nil)}
            law)]
    (into [r @fb] @seen)))

(def ^:private depth-law (list 'forall '[t Tree] '(<= 0 (writ.spec-demo.kernel-trees/depth t))))

(deftest a-law-stopped-by-its-budget-keeps-a-build-made-alongside-it
  (testing "a system build commits while a law runs, and the law then runs out of time: the
            build's declarations stay in the session, the law's do not (a law's declarations
            commit only when it is checked, writ.lean.core/atomically)"
    (kl/ensure-session!)
    (let [[r b model inside?] (law-alongside-build
                               #(kl/check-law K 'depth depth-law tree-tenv {:max-heartbeats small-budget})
                               #(rch/eval-forms! '[(a/defn LawAlong.b1 [] Nat 1)]))]
      (is (= [:not-checked :budget] [(:kernel r) (:reason r)]) (pr-str r))
      (is (= :ok b))
      (is inside? "the law's model was declared where the law ran")
      (is (declared? "LawAlong.b1") "the build's declaration stays")
      (is (not (declared? model)) "the law's does not")))
  (testing "check-laws runs in a session of its own: a build made alongside it stays, and none
            of its laws' declarations reaches the session"
    (kl/ensure-session!)
    (let [[out b model inside?] (law-alongside-build
                                 #(kl/check-laws K [{:law 'depth :prop depth-law :status :proved}]
                                                 tree-tenv {:max-heartbeats small-budget})
                                 #(rch/eval-forms! '[(a/defn LawAlong.b2 [] Nat 1)]))]
      (is (= :not-checked (get-in out [:results 0 :kernel :status])) (pr-str out))
      (is (= :ok b))
      (is inside?)
      (is (declared? "LawAlong.b2") "the build's declaration stays")
      (is (not (declared? model)) "the check's does not"))))

(deftest a-decision-stopped-by-the-budget-does-not-start-the-script
  (testing "the split runs out of time: the law is :budget, and the script, which would build
            the model's lemmas off the clock first, is not run (it ran 10 s past a 5 s budget)"
    (kl/ensure-session!)
    (let [scripts (atom 0)
          r (with-redefs-fn {#'split/check-split-conforms!
                             (fn [& _] (throw (ex-info "the proof's heartbeat budget ran out" {:kind :writ.lean/budget :limit :heartbeats})))
                             #'writ.lean.clj-model.boundary/prove-conforms!
                             (fn [& _] (swap! scripts inc) nil)}
              #(check 'law '(forall [x Int] (= x x))))]
      (is (= [:not-checked :budget] [(:kernel r) (:reason r)]) (pr-str r))
      (is (zero? @scripts)))))

(deftest every-law-over-an-open-record-stops-at-its-budget
  ;; ewd840's rank proof over an open record of states (writ.spec-demo.ewd840-open): its laws
  ;; grind to the budget; at 5 s one ran 80 s, a kernel check and the script's fallback past
  ;; it. What a law spends past its budget (each heartbeat after it throws, and counts) is a
  ;; few heartbeats, not another check.
  (let [seen (atom [])
        check-law kl/check-law]
    (with-redefs-fn {#'kl/check-law
                     (fn [& args]
                       (let [o (apply check-law args)]
                         (swap! seen conj [(second args) (:kernel o) (:reason o) (:heartbeats o)])
                         o))}
      #(spec/check 'writ.spec-demo.ewd840-open
                   {:seed 42 :adequacy false :cache false :kernel {:max-heartbeats small-budget}}))
    (is (< 5 (count @seen)))
    (doseq [[law kernel reason beats] @seen]
      (is (not= :timeout reason) (pr-str [law kernel reason beats]))
      (is (< beats (+ small-budget 1000)) (pr-str [law kernel reason beats])))))

(def ^:private RL 'writ.spec-demo.kernel-rec-lit)
(defn- rl [s] (symbol (str RL) (str s)))

(defn- check-rl [prop]
  (kl/ensure-session!)
  (kl/check-law RL 'law prop {} budget))

(deftest a-recursive-fn-called-with-a-literal-is-checked
  (testing "an empty literal, the law's variable in the result: the recursion's theorems are
            stated for every value of the variables the result reads (they were left free, and
            a local of a later proof took their place: 'Type mismatch in application')"
    (doseq [lit ['() nil []]]
      (let [r (check-rl (list 'forall '[acc Int] (list '= (list (rl 'tot) lit 'acc) 'acc)))]
        (is (= :checked (:kernel r)) (str (pr-str lit) " " (:reason r) " " (:detail r))))))
  (testing "the literal in another position, and a variable only the result reads"
    (doseq [prop [(list 'forall '[acc Int] (list '= (list (rl 'add-to) 'acc nil) 'acc))
                  (list 'forall '[a Int] (list '= (list '+ 'a (list (rl 'tot) nil 0)) 'a))]]
      (let [r (check-rl prop)]
        (is (= :checked (:kernel r)) (str prop " " (:reason r) " " (:detail r))))))
  (testing "a literal map, set, string, vector, keyword or number as the recursive argument; the
            law's hypothesis bounds the count past overflow"
    (doseq [prop [(list 'forall '[n Int] (list '= (list (rl 'cnt-to) {} 'n) 'n))
                  (list 'forall '[n Int] (list '= (list (rl 'cnt-to) #{} 'n) 'n))
                  (list 'forall '[n Int] (list '= (list (rl 'cnt-to) "" 'n) 'n))
                  (list 'forall '[n Nat] (list '=> '(< n 1000) (list '= (list (rl 'cnt-to) {:a 1} 'n) '(+ 1 n))))
                  (list 'forall '[n Nat] (list '=> '(< n 1000) (list '= (list (rl 'cnt-to) [1 2] 'n) '(+ 2 n))))
                  (list 'forall '[n Nat] (list '=> '(< n 1000) (list '= (list (rl 'cnt-to) "ab" 'n) '(+ 2 n))))
                  (list 'forall '[n Int] (list '= (list (rl 'keep-first) :k 'n) :k))
                  (list 'forall '[n Int] (list '= (list (rl 'keep-first) 7 'n) 7))
                  (list 'forall '[n Int] (list '= (list (rl 'keep-first) "s" 'n) "s"))
                  (list 'forall '[x Int] (list '= (list (rl 'keep-first) 'x 3) 'x))
                  (list 'forall '[x Int] (list '= (list (rl 'down) 5) 0))]]
      (let [r (check-rl prop)]
        (is (= :checked (:kernel r)) (str prop " " (:reason r) " " (:detail r))))))
  (testing "a false law about such a call is not checked"
    (doseq [prop [(list 'forall '[acc Int] (list '= (list (rl 'tot) nil 'acc) '(inc acc)))
                  (list 'forall '[n Nat] (list '=> '(< n 1000) (list '= (list (rl 'cnt-to) "ab" 'n) '(+ 3 n))))]]
      (is (= :not-checked (:kernel (check-rl prop))) (str prop)))))

(deftest a-refinement-inside-a-data-type-is-a-hypothesis
  (let [[g] (kl/law-fn '(forall [as (Vec Alarm)] (vector? as))
                       {'Alarm {:ctors {'alarm {:fields ['Any 'Every]}} :params []}
                        :writ.spec/refines {'Every {:var 'e :base 'Any :pred '(or (nil? e) (int? e))}}})]
    (is (str/includes? (pr-str (:fn g)) "(clojure.core/case (clojure.core/first"))))

;; ── Value codecs in the evidence ──────────────────────────────────────────────────────

(deftest evidence-over-value-codecs-verifies-on-init
  (kl/ensure-session!)
  (let [tenv {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}}
        rs [{:law 'a-map :status :proved :prop '(forall [m (Map Keyword Int)] (map? m))}
            {:law 'a-tree :status :proved :prop '(forall [t Tree] (keyword? (first t)))}
            {:law 'any :status :proved :prop '(forall [x Any] (or (nil? x) (some? x)))}]
        {:keys [results evidence]} (kl/check-laws K rs tenv budget)]
    (is (every? #(= :kernel-checked (get-in % [:kernel :status])) results) (pr-str (map :kernel results)))
    (testing "the export carries the codecs' inductives and encoders, and writ.bundle.kernel
              admits them on Init and holds each theorem to its conformance statement"
      (is (= {:ok true :kernel-checked '[a-map a-tree any]}
             ((requiring-resolve 'writ.bundle.kernel/verify) evidence '#{a-map a-tree any}))))))

;; ── The session's base ───────────────────────────────────────────────────────────────

(deftest a-models-lemmas-are-made-once-for-every-check
  (kl/ensure-session!)
  (let [lemmas @#'kl/lemma-env
        p (list 'forall '[a Nat, b Nat] (list '= (list (f 'add) 'a 'b) (list (f 'add) 'b 'a)))
        rs [{:law 'add-commutes :status :proved :prop p}]
        made (atom [])
        orig @#'proof/with-op-lemmas
        ;; the script makes the lemmas: the split, which proves this law without them, is
        ;; left out
        run #(with-redefs [proof/with-op-lemmas (fn [env ops] (swap! made into ops) (orig env ops))
                           split/check-split-conforms! (fn [_] (throw (ex-info "no split here" {})))]
               (kl/check-laws K rs {} budget))
        verdicts (fn [r] (map #(dissoc (:kernel %) :ms :charged-ms) (:results r)))
        _ (reset! lemmas @@#'kl/model-env)
        cold (run)
        made-cold @made
        _ (reset! made [])
        warm (run)]
    (testing "the first check makes the model's lemmas in their own env, not the session's base"
      (is (some #{"CljM.add"} made-cold) (pr-str made-cold))
      (is (contains? (env/get-extension @lemmas :clj-model-lemmas {}) "CljM.add"))
      (is (not (contains? (env/get-extension @@#'kl/base-env :clj-model-lemmas {}) "CljM.add"))))
    (testing "a later check takes them from there"
      (is (empty? @made) (pr-str @made)))
    (testing "with the same verdict and evidence"
      (is (= [:kernel-checked] (map :status (verdicts cold))))
      (is (= (verdicts cold) (verdicts warm)))
      (is (= (:evidence cold) (:evidence warm))))))

;; ── Graph, step and termination laws ───────────────────────────────────────────────────

(deftest graph-step-and-termination-laws-are-ordinary-laws
  (kl/ensure-session!)
  (let [p (list 'forall '[a Nat, b Nat] (list '= (list (f 'add) 'a 'b) (list (f 'add) 'b 'a)))
        rs [{:law 'g:s:add :kind :graph-edge :status :proved :graph 'g :total true :prop p}
            {:law 'g:s:add:cases :kind :graph-guard :status :proved :graph 'g :guard-law true :prop '(forall [a Nat] (not (and (< a 1) (> a 2))))}
            {:law 'add:decreases:1 :kind :termination :status :proved :termination true :guard-law true
             :prop '(forall [n Nat] (=> (pos? n) (and (<= 0 (dec n)) (< (dec n) n))))}
            {:law 'held-at :kind :law :status :proved :hypothesis-witness '[3] :prop p}
            {:law 'g:s:add->t :kind :graph-step :status :proved :step-of 'g :prop '(exists [a Nat] (= a 3))}
            {:law 'f:keeps-requires :kind :keeps-requires :status :proved :guard-law true :total true
             :prop (list 'forall '[a Nat] (list 'vector? [(list (f 'add) 'a 'a)]))}]
        by (into {} (map (juxt :law :kernel)) (:results (kl/check-laws K rs {} budget)))]
    (testing "a graph obligation, a guard's cases, a termination obligation and a law with a
              hypothesis witness are each checked as the law they state"
      (doseq [l '[g:s:add g:s:add:cases add:decreases:1 held-at]]
        (is (= :kernel-checked (:status (by l))) (str l " " (pr-str (by l))))))
    (testing "an exists (a step that is taken) is out of scope"
      (is (= [:not-checked :out-of-scope "an exists"] ((juxt :status :reason :detail) (by 'g:s:add->t)))))
    (testing "a component's :keeps-requires is out of scope: its meaning rests on writ's wrapping"
      (is (= [:not-checked :out-of-scope] ((juxt :status :reason) (by 'f:keeps-requires))))
      (is (re-find #":requires" (:detail (by 'f:keeps-requires)))))))

(deftest a-check-takes-its-graph-obligations-and-refinements
  (let [r (spec/check 'writ.spec-demo.account-spec {:seed 1 :kernel budget})
        by (into {} (map (juxt :law identity)) (:laws r))
        k #(:kernel (by %))]
    (testing "a law over a refinement of the spec (its predicate a form in the check's type env)"
      (is (= :kernel-checked (:status (k 'withdraw-pays-out))) (pr-str (k 'withdraw-pays-out))))
    (testing "an edge's landing law"
      (is (= :kernel-checked (:status (k 'account:open:withdraw))) (pr-str (k 'account:open:withdraw)))
      (is (= :kernel-checked (:status (k 'account:open:close))) (pr-str (k 'account:open:close))))
    (testing "a witnessed step is not attempted"
      (is (= :not-attempted (:reason (k 'account:open:close->closed)))))))

;; ── throws? ───────────────────────────────────────────────────────────────────────────

(deftest a-law-that-says-nothing-throws-is-checked
  (testing "throws? is false where the model answers"
    (let [[g] (kl/law-fn (list 'forall '[x Nat] (list 'not (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg 'x)))) {})]
      (is (not (str/includes? (pr-str (:fn g)) "throws?")))))
  (doseq [[law prop] [['nat-never-throws (list 'forall '[x Nat] (list 'not (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg 'x))))]
                      ['add-never-throws (list 'forall '[a Int, b Int] (list '= false (list 'writ.spec/throws? (list (f 'add) 'a 'b))))]
                      ['above-zero (list 'forall '[x Int] (list '=> '(<= 0 x) (list 'not (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg 'x)))))]]]
    (let [r (check law prop)]
      (is (= :checked (:kernel r)) (str law " " (:reason r) " " (:detail r))))))

(deftest a-fn-named-throws?-that-is-not-writs-is-called
  (binding [*ns* (create-ns 'writ.lean.clj-model-laws-test.refers-throws)]
    (refer 'clojure.core)
    (refer 'writ.spec :only '[throws?]))
  (testing "the target's own throws? is a call, not writ's operator"
    (let [[g] (kl/law-fn '(forall [x Nat] (not (writ.spec-demo.kernel-throws/throws? x))) {})]
      (is (str/includes? (pr-str (:fn g)) "writ.spec-demo.kernel-throws/throws?")))
    (let [r (do (kl/ensure-session!)
                (kl/check-law 'writ.spec-demo.kernel-throws 'not-seven
                              '(forall [x Nat] (not (writ.spec-demo.kernel-throws/throws? x))) {} {}))]
      (is (not= :checked (:kernel r)) "false at 7, so never checked")))
  (testing "a local named throws? shadows writ's"
    (let [[g] (binding [kl/*spec-ns* 'writ.lean.clj-model-laws-test.refers-throws]
                (kl/law-fn '(forall [x Nat] (let [throws? (fn [y] (= y 7))] (not (throws? x)))) {}))]
      (is (str/includes? (pr-str (:fn g)) "(throws? x)"))))
  (testing "writ's throws?, referred by its simple name in the spec's namespace, is writ's"
    (let [[g] (binding [kl/*spec-ns* 'writ.lean.clj-model-laws-test.refers-throws]
                (kl/law-fn '(forall [x Nat] (not (throws? (writ.spec-demo.kernel-throws/non-neg x)))) {}))]
      (is (not (str/includes? (pr-str (:fn g)) "throws?"))))))

;; a law of writ.spec-demo.ref's `at` (`(nth v i)`)
(def ^:private R 'writ.spec-demo.ref)

(deftest a-law-that-says-something-throws-is-checked-in-throw-mode
  (testing "the model tells a throw from no claim, so a throw is shown"
    (doseq [[law prop] [['negative-throws (list 'forall '[x Int] (list '= (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg 'x)) '(< x 0)))]
                        ['always-throws (list 'forall '[x Nat] (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg (list '- -1 'x))))]
                        ['a-negative-index-throws (list 'forall '[v (Vec Nat)] (list 'writ.spec/throws? (list 'writ.spec-demo.ref/at 'v -1)))]
                        ['reading-a-short-vector (list 'forall '[v (Vec Nat), i Nat]
                                                       (list '=> '(< i 1000) (list '= (list 'writ.spec/throws? (list 'writ.spec-demo.ref/at 'v 'i)) '(>= i (count v)))))]]]
      (let [r (do (kl/ensure-session!) (kl/check-law R law prop {} budget))]
        (is (= [:checked :throw] [(:kernel r) (:mode r)]) (str law " " (:reason r) " " (:detail r)))
        (is (every? #{"propext" "Quot.sound" "Classical.choice"} (:axioms r)) (str law)))))
  (testing "a throws law that does not hold is not checked"
    (doseq [[law prop] [['zero-throws (list 'forall '[x Int] (list '= (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg 'x)) '(<= x 0)))]
                        ['int-never-throws (list 'forall '[x Int] (list 'not (list 'writ.spec/throws? (list 'writ.spec-demo.kernel-throws/non-neg 'x))))]]]
      (let [r (check law prop)]
        (is (= [:not-checked :throws] [(:kernel r) (:reason r)]) (str law " " (:detail r))))))
  (testing "past int range nth throws on Jolt whatever the count, so reading-past-the-end-throws
            is false of a vector longer than 2^31: not checked"
    (let [r (kl/check-law R 'reading-past-the-end-throws
                          (list 'forall '[v (Vec Nat), i Nat] (list '= (list 'writ.spec/throws? (list 'writ.spec-demo.ref/at 'v 'i)) '(>= i (count v))))
                          {} budget)]
      (is (= [:not-checked :throws] [(:kernel r) (:reason r)])))))

;; laws of writ.spec-demo.kernel-throws: throws inside callbacks and recursion
(def ^:private KT 'writ.spec-demo.kernel-throws)
(defn- kt [s] (symbol (str KT) (str s)))

(deftest a-throw-inside-a-callback-or-recursion-is-checked
  (testing "a callback that throws on some element, eager (mapv) or realised by throws? (map),
            and recursion that throws at its first step"
    (doseq [[law prop] [['mapv-throws-on-a-negative
                         (list 'forall '[xs (List Int)] (list '= (list 'writ.spec/throws? (list (kt 'all-non-neg) 'xs)) '(boolean (some neg? xs))))]
                        ['map-throws-on-a-negative
                         (list 'forall '[xs (List Int)] (list '= (list 'writ.spec/throws? (list 'map (kt 'non-neg) 'xs)) '(boolean (some neg? xs))))]
                        ['countdown-throws-below-zero
                         (list 'forall '[n Int] (list '=> '(< n 0) (list 'writ.spec/throws? (list (kt 'countdown) 'n))))]
                        ['check-all-throws-on-a-negative-head
                         (list 'forall '[x Int, xs (List Int)] (list '=> '(< x 0) (list 'writ.spec/throws? (list (kt 'check-all) '(cons x xs)))))]]]
      (let [r (do (kl/ensure-session!) (kl/check-law KT law prop {} budget))]
        (is (= [:checked :throw] [(:kernel r) (:mode r)]) (str law " " (:reason r) " " (:detail r)))
        (is (every? #{"propext" "Quot.sound" "Classical.choice"} (:axioms r)) (str law)))))
  (testing "a false law about a callback's or a recursion's throw is not checked"
    (doseq [[law prop] [['mapv-always-throws (list 'forall '[xs (List Int)] (list 'writ.spec/throws? (list (kt 'all-non-neg) 'xs)))]
                        ['mapv-throws-on-a-positive
                         (list 'forall '[xs (List Int)] (list '= (list 'writ.spec/throws? (list (kt 'all-non-neg) 'xs)) '(boolean (some pos? xs))))]
                        ['countdown-throws-at-zero
                         (list 'forall '[n Int] (list '=> '(<= n 0) (list 'writ.spec/throws? (list (kt 'countdown) 'n))))]]]
      (let [r (do (kl/ensure-session!) (kl/check-law KT law prop {} budget))]
        (is (= [:not-checked :throws] [(:kernel r) (:reason r)]) (str law " " (:detail r)))))))

;; ── The check's :kernel option and the bundle ───────────────────────────────────────────

(def ^:private bundle-path
  (str (System/getProperty "java.io.tmpdir") "/writ-kernel-laws-" (System/nanoTime) ".bundle"))

(def ^:private report
  (delay (spec/check 'writ.spec-demo.kernel-laws-spec {:kernel budget :bundle bundle-path})))

(deftest a-check-reports-each-law-the-kernel-checked
  (let [by (into {} (map (juxt :law identity)) (:laws @report))
        k #(:kernel (by %))]
    (is (= :kernel-checked (:status (k 'add-commutes))))
    (is (= :kernel-checked (:status (k 'clamp-stays-in-range))))
    (is (= :kernel-checked (:status (k 'double-all-keeps-the-count))))
    (testing "a fold writ proved by generalising its accumulator, argued by its invariant
              (writ.lean.clj-model.hints, writ-x9d.3)"
      (is (= :kernel-checked (:status (k 'total-is-not-negative)))))
    (testing "each signed fn's totality law goes to the kernel like any other law"
      (is (= :kernel-checked (:status (k 'add:total))))
      (is (= :kernel-checked (:status (k 'double-all:total))))
      (is (= :kernel-checked (:status (k 'total:total)))))
    (testing "a law writ only tested is attempted too, and keeps writ's status"
      (is (= :kernel-checked (:status (k 'a-label-is-a-string))))
      (is (= :kernel-checked (:status (k 'an-area-is-not-negative))))
      (is (#{:tested :unproved} (:status (by 'a-label-is-a-string))))))
  (testing "the signed fns' totality laws are counted apart, as writ's proof count does"
    (is (= {:checked 6 :tested-checked 2 :laws 6 :not-checked {}
            :total {:checked 6 :tested-checked 2 :fns 6 :not-checked {}}}
           (:kernel @report)))
    (is (str/includes? (:message @report) "6 of 6 laws checked by writ's kernel"))
    (is (re-find #"proved by the kernel, though writ only tested them \(2[^)]*\): a-label-is-a-string, an-area-is-not-negative\n"
                 (:message @report)))
    (is (str/includes? (:message @report) "6 of 6 signed fns' totality laws checked by writ's kernel"))
    (is (re-find #"proved by the kernel, though writ only tested them \(2[^)]*\): double-all:total, label:total\n"
                 (:message @report)))
    (is (not (str/includes? (:message @report) "not checked"))))
  (testing "a fn the kernel proved total is proved total, though writ only tested it"
    (is (= {:proved 6 :kernel 2 :tested 0 :fns 6} (get-in @report [:proof :total])))
    (is (str/includes? (:message @report)
                       "6 of 6 signed fns proved total (2 by the kernel, though writ only tested them: double-all, label)")
        (:message @report)))
  (testing "the statuses and :require are as they are without :kernel"
    (let [plain (spec/check 'writ.spec-demo.kernel-laws-spec {})]
      (is (= (map (juxt :law :status) (:laws plain)) (map (juxt :law :status) (:laws @report))))
      (is (= (:ok plain) (:ok @report)))
      (is (not-any? :kernel (:laws plain)))
      (is (not (contains? plain :kernel))))))

(deftest attempt-proved-takes-only-the-proved-laws
  (let [r (spec/check 'writ.spec-demo.kernel-laws-spec {:kernel (merge budget {:attempt :proved})})
        by (into {} (map (juxt :law :kernel)) (:laws r))]
    (is (= [:not-checked :not-proved] ((juxt :status :reason) (by 'a-label-is-a-string))))
    (is (= {:checked 4 :tested-checked 0 :laws 6 :not-checked {:not-proved 2}
            :total {:checked 4 :tested-checked 0 :fns 6 :not-checked {:not-proved 2}}}
           (:kernel r)))
    (is (str/includes? (:message r) "4 of 6 laws checked by writ's kernel"))
    (is (str/includes? (:message r) "4 of 6 signed fns proved total; threw on no test, not proved: double-all, label")
        "a totality law the kernel did not check is as writ left it")))

(deftest a-law-writ-did-not-hold-is-not-attempted
  (kl/ensure-session!)
  (let [{:keys [results]} (kl/check-laws K [{:law 'broken :status :failed :prop '(forall [x Nat] (= x x))}] {} budget)]
    (is (= [:not-checked :not-attempted] ((juxt :status :reason) (:kernel (first results)))))))

(defn- reid [b] (assoc b :id (canonical/content-id (dissoc b :id))))

(def ^:private dir
  (str (System/getProperty "java.io.tmpdir") "/writ-kernel-evidence-" (System/nanoTime)))

(defn- write-copy!
  "Write bundle b and kernel evidence text ev (none when nil) under name nm in dir; the
  bundle's path."
  [nm b ev]
  (let [p (str dir "/" nm)]
    (io/make-parents p)
    (spit p (pr-str b))
    (let [kf (bundle/kernel-evidence-file p (:kernel b))]
      (.delete kf)
      (when ev (spit kf ev)))
    p))

(defn- rebind
  "Bundle b naming evidence text ev by its sha256, its id made again."
  [b ev]
  (reid (assoc-in b [:kernel :sha256] (writ.hash/sha256 ev))))

(defn- edit-evidence
  "Evidence text ev with its map changed by g."
  [ev g]
  (pr-str (g (edn/read-string ev))))

(defn- tamper-theorem
  "Evidence text ev with the last theorem record of its export changed by g."
  [ev g]
  (edit-evidence ev (fn [m]
                      (let [lines (vec (str/split-lines (:export m)))
                            i (last (keep-indexed (fn [i l] (when (str/starts-with? l "{\"thm\"") i)) lines))]
                        (assoc m :export (str/join "\n" (update lines i #(json/write-str (g (json/read-str %))))))))))

(defn- verify-with
  "bundle/verify of bundle b with evidence text ev beside it."
  [nm b ev]
  (bundle/verify (write-copy! nm b ev)))

(deftest the-kernel-evidence-is-a-file-beside-the-bundle
  @report
  (let [b (edn/read-string (slurp bundle-path))
        kf (bundle/kernel-evidence-file bundle-path (:kernel b))
        ev (slurp kf)
        r (bundle/verify bundle-path)]
    (testing "the bundle names it, by its sha256 and its laws; the theorems are not in the bundle"
      (is (= (str (.getName (io/file bundle-path)) ".kernel.edn") (get-in b [:kernel :file])))
      (is (= (writ.hash/sha256 ev) (get-in b [:kernel :sha256])))
      (is (= #{'add-commutes 'clamp-stays-in-range 'double-all-keeps-the-count
               'a-label-is-a-string 'an-area-is-not-negative 'total-is-not-negative
               'add:total 'clamp:total 'double-all:total 'label:total 'shape-area:total 'total:total}
             (set (get-in b [:kernel :laws]))))
      (is (not (contains? (:kernel b) :export)))
      (is (< (count (slurp bundle-path)) (count ev))))
    (is (:ok r) (pr-str (select-keys r [:error :detail])))
    (is (= (set (get-in b [:kernel :laws])) (set (:kernel-checked r))))
    (is (= #{'a-label-is-a-string 'an-area-is-not-negative 'double-all:total 'label:total} (set (:kernel-tested r)))
        "the laws writ only tested, which the bundle does not replay")
    (testing "a bundle value is checked against the file opts name"
      (is (= (set (:kernel-checked r)) (set (:kernel-checked (bundle/verify b {:kernel-file kf}))))))
    (testing "with the file missing, the laws replay but none is reported kernel-checked"
      (let [m (verify-with "missing.bundle" b nil)]
        (is (:ok m))
        (is (= [] (:kernel-checked m)))
        (is (= :evidence-missing (get-in m [:kernel-unverified :reason])))
        (is (= (get-in b [:kernel :laws]) (get-in m [:kernel-unverified :laws]))))
      (is (= :no-evidence-file (get-in (bundle/verify b) [:kernel-unverified :reason]))
          "a bundle value with no file named"))
    (testing "an edited evidence file is refused"
      (is (= :kernel-evidence-mismatch
             (:error (verify-with "edited.bundle" b (str/replace-first ev "CljM" "CljN")))))
      (is (= :kernel-evidence-mismatch (:error (verify-with "appended.bundle" b (str ev " "))))))
    (testing "another bundle's evidence file is refused"
      (let [other (edit-evidence ev #(update % :laws (comp vec rest)))]
        (is (= :kernel-evidence-mismatch (:error (verify-with "swapped.bundle" b other))))))
    (testing "the reference's sha256 edited without a new id: the bundle is refused"
      (let [other (str ev " ")]
        (is (= :invalid-bundle
               (:error (verify-with "rehashed.bundle" (assoc-in b [:kernel :sha256] (writ.hash/sha256 other)) other))))))
    (testing "evidence edited and the bundle bound to it again: the kernel refuses it"
      (let [thms (keep (fn [l] (when (str/starts-with? l "{\"thm\"") (json/read-str l)))
                       (str/split-lines (:export (edn/read-string ev))))
            other (first thms)
            forged (fn [nm ev'] (:error (verify-with nm (rebind b ev') ev')))]
        (is (= :invalid-bundle (:error (verify-with "dropped.bundle" (update-in b [:kernel :laws] pop) ev)))
            "its id no longer matches")
        (is (= :kernel-evidence-mismatch
               (forged "fewer.bundle" (edit-evidence ev #(update % :laws (comp vec rest))))))
        (is (= :kernel-rejected
               (forged "statement.bundle" (tamper-theorem ev #(assoc-in % ["thm" "type"] (get-in other ["thm" "type"])))))
            "a statement altered")
        (is (= :kernel-rejected
               (forged "proof.bundle" (tamper-theorem ev #(assoc-in % ["thm" "value"] (get-in other ["thm" "value"])))))
            "a proof altered")
        (is (= :kernel-statement-rejected
               (forged "codecs.bundle" (edit-evidence ev #(update-in % [:laws 0 :theorems 0 :codecs] (fn [cs] (mapv (constantly "CljM.encBool") cs)))))))
        (is (= :kernel-evidence-mismatch
               (forged "unknown.bundle" (edit-evidence ev #(assoc-in % [:laws 0 :law] 'no-such-law))))
            "a law the bundle does not name")
        (is (= :kernel-unsafe-declaration
               (forged "axiom.bundle" (edit-evidence ev #(update % :export str "\n{\"axiom\":{\"name\":0,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}")))))))))

;; ── :require :total met by the kernel ─────────────────────────────────────────────────

(def ^:private total-bundle-path
  (str (System/getProperty "java.io.tmpdir") "/writ-kernel-total-" (System/nanoTime) ".bundle"))

(def ^:private total-report
  (delay (spec/check 'writ.spec-demo.kernel-total-spec
                     {:adequacy false :kernel budget :bundle total-bundle-path})))

(deftest a-kernel-checked-totality-law-meets-require-total
  (testing "without the kernel, two fns writ only tested fail :require :total"
    (let [plain (spec/check 'writ.spec-demo.kernel-total-spec {:adequacy false})]
      (is (not (:ok plain)))
      (is (= #{'double-all:total 'label:total}
             (set (keep #(when (= :unproved (:status %)) (:law %)) (:laws plain)))))
      (is (= {:proved 4 :tested 2 :fns 6} (get-in plain [:proof :total])))
      (is (str/includes? (:message plain) "4 of 6 signed fns proved total; threw on no test, not proved: double-all, label"))))
  (testing "with it, the kernel's proof of their totality is the proof :require :total asks for"
    (let [r @total-report
          by (into {} (map (juxt :law identity)) (:laws r))]
      (is (:ok r) (:message r))
      (doseq [l '[double-all:total label:total]]
        (is (= [:tested #{:test :kernel} :proved :kernel-checked]
               ((juxt :status :evidence :require (comp :status :kernel)) (by l)))
            "writ's status stays writ's while :evidence records both :test and :kernel"))
      (is (= {:proved 6 :kernel 2 :tested 0 :fns 6} (get-in r [:proof :total])))
      (is (str/includes? (:message r) "6 of 6 signed fns proved total (2 by the kernel, though writ only tested them: double-all, label)")
          (:message r))))
  (testing "a kernel that does not take them leaves them unmet"
    (let [r (spec/check 'writ.spec-demo.kernel-total-spec {:adequacy false :kernel (merge budget {:attempt :proved})})]
      (is (not (:ok r)))
      (is (= :unproved (:status (first (filter #(= 'label:total (:law %)) (:laws r)))))))))

(deftest a-bundle-replays-the-kernel-evidence-require-total-rests-on
  @total-report
  (let [b (edn/read-string (slurp total-bundle-path))
        kf (bundle/kernel-evidence-file total-bundle-path (:kernel b))
        ev (slurp kf)]
    (testing "the bundle names the laws whose required proof is the kernel's"
      (is (= '[double-all:total label:total] (get-in b [:kernel :required]))))
    (testing "verified, the kernel checks them again"
      (let [r (bundle/verify total-bundle-path)]
        (is (:ok r) (pr-str (select-keys r [:error :detail])))
        (is (= '[double-all:total label:total] (:kernel-required r)))))
    (testing "with no evidence to check, the requirement is not taken on trust"
      (let [m (verify-with "total-missing.bundle" b nil)]
        (is (= :kernel-required-unverified (:error m)) (pr-str m))
        (is (= '[double-all:total label:total] (get-in m [:detail :laws]))))
      (is (= :kernel-required-unverified (:error (bundle/verify b))) "a bundle value with no file named")
      (is (:ok (bundle/verify b {:kernel-file kf}))))
    (testing "evidence the kernel refuses fails the requirement with it"
      (is (= :kernel-evidence-mismatch (:error (verify-with "total-edited.bundle" b (str ev " "))))))
    (testing "a required law the evidence does not check is refused"
      (is (= :invalid-bundle
             (:error (bundle/verify (reid (update-in b [:kernel :required] conj 'add-commutes:nope)) {:kernel-file kf}))))
      (is (= :invalid-bundle
             (:error (bundle/verify (reid (assoc-in b [:kernel :required] [])) {:kernel-file kf})))))))

;; ── :require :kernel ──────────────────────────────────────────────────────────────────

(def ^:private kernel-req-bundle-path
  (str (System/getProperty "java.io.tmpdir") "/writ-require-kernel-" (System/nanoTime) ".bundle"))

(deftest a-spec-can-require-kernel-evidence
  (testing "with :require :kernel, kernel-checked laws pass even when writ only tested them"
    (let [r (spec/check 'writ.spec-demo.kernel-laws-spec
                        {:adequacy false :require :kernel :kernel budget :bundle kernel-req-bundle-path})
          by (into {} (map (juxt :law identity)) (:laws r))]
      (is (:ok r) (:message r))
      (is (= :kernel (:require (:proof r))))
      (is (= #{:test :writ-proof :kernel} (:evidence (by 'add-commutes))))
      (is (= #{:test :kernel} (:evidence (by 'a-label-is-a-string))))
      (is (= #{:test :kernel} (:evidence (by 'double-all:total))))
      (let [b (edn/read-string (slurp kernel-req-bundle-path))
            v (bundle/verify kernel-req-bundle-path)]
        (is (:ok v) (pr-str (select-keys v [:error :detail])))
        (is (= (set (map :law (:laws r))) (set (get-in b [:kernel :required])))))))
  (testing "with :require :kernel and a law not checked by the kernel, check fails cleanly"
    (let [r (spec/check 'writ.spec-demo.kernel-laws-spec
                        {:adequacy false :require :kernel :kernel (merge budget {:attempt :proved})})
          l (first (filter #(= 'a-label-is-a-string (:law %)) (:laws r)))]
      (is (not (:ok r)))
      (is (= :unproved (:status l)))
      (is (= :not-proved (:unproved-reason l)))
      (is (= #{:test} (:evidence l)))
      (is (str/includes? (:message r) "requires kernel evidence")))))

;; ── A forall over fns ───────────────────────────────────────────────────────────────────

(def ^:private keep-where 'writ.spec-demo.ref/keep-where)

(deftest a-law-over-fns-is-checked-for-every-fn-of-its-type
  (testing "a fn binder is one case: a Lean function of its argument types, called through
            its codec"
    (let [[g & more] (kl/law-fn '(forall [p (-> Nat Bool), q (-> Int String Keyword)] (p 1)) {})]
      (is (nil? more))
      (is (= '[f_1 :- (=> Nat Bool) f_2 :- (=> Int (=> String String))] (:params g)))))
  (testing "a fn whose argument or result has several representations, or no codec, is refused"
    (is (= :unsupported-type (first (refusal '(forall [p (-> Nat (List Nat))] (p 1))))))
    (is (= :unsupported-type (first (refusal '(forall [p (-> (List Nat) Bool)] (p [1]))))))
    (is (= :unsupported-type (first (refusal '(forall [p (-> Any Bool)] (p 1))))))
    (is (= :unsupported-type (first (refusal '(forall [p (-> (-> Nat Nat) Bool)] (p 1)))))))
  ;; ref's keeping-goes-in-order compares two seqs of unknown elements with `=`, which the
  ;; model's lemmas do not reduce yet (the same without a fn binder): not checked
  (testing "ref's laws over a predicate"
    (doseq [[law prop] [['what-is-kept-passes
                         (list 'forall '[p (-> Nat Bool), xs (List Nat)] (list 'every? 'p (list keep-where 'p 'xs)))]
                        ['what-passes-is-kept
                         (list 'forall '[p (-> Nat Bool), xs (List Nat)]
                               (list '= '(count (filter p xs)) (list 'count (list keep-where 'p 'xs))))]]]
      (let [r (check law prop)]
        (is (= :checked (:kernel r)) (str law " " (:reason r) " " (:detail r))))))
  (testing "a false law over a predicate is not checked"
    (let [r (check 'all-is-kept (list 'forall '[p (-> Nat Bool), xs (List Nat)]
                                      (list '= '(count xs) (list 'count (list keep-where 'p 'xs)))))]
      (is (= :not-checked (:kernel r)))
      (is (= :script-failed (:reason r)) (pr-str r))))
  (testing "its evidence is checked again by the bundle's verifier"
    (let [prop (list 'forall '[p (-> Nat Bool), xs (List Nat)] (list 'every? 'p (list keep-where 'p 'xs)))
          {:keys [results evidence]} (kl/check-laws K [{:law 'kept :status :tested :prop prop}] {} budget)]
      (is (= :kernel-checked (get-in (first results) [:kernel :status])) (pr-str (:kernel (first results))))
      (is (= {:ok true :kernel-checked ['kept]}
             ((requiring-resolve 'writ.bundle.kernel/verify) evidence #{'kept}))))))

;; ── A component's :requires kept at each call ──────────────────────────────────────────

(deftest a-components-requires-kept-at-each-call-is-checked
  (let [r (spec/check 'writ.spec-demo.wallet-spec {:seed 1 :kernel budget})
        by (into {} (map (juxt :law identity)) (:laws r))]
    (testing "a call that meets spend's :requires on every input"
      (is (= :kernel-checked (get-in (by 'pay-one:keeps-requires) [:kernel :status]))
          (pr-str (by 'pay-one:keeps-requires))))
    (testing "writ's tests find the call that breaks it"
      (is (= :failed (:status (by 'pay:keeps-requires))))))
  (testing "taken to the kernel anyway, the call that breaks it is not checked"
    (kl/ensure-session!)
    (let [cs (:writ.spec/components ((requiring-resolve 'writ.spec.instrument/entry) 'writ.spec-demo.wallet-spec nil))
          prop '(forall [p Int, amt Nat] (vector? [(writ.spec-demo.wallet/pay p amt)]))
          {:keys [results]} (kl/check-laws 'writ.spec-demo.wallet-spec
                                           [{:law 'pay:keeps-requires :kind :keeps-requires :status :tested :guard-law true :total true :prop prop}]
                                           {} (merge budget {:writ.spec/components cs}))]
      (is (= [:not-checked :script-failed] ((juxt :status :reason) (:kernel (first results))))
          (pr-str (:kernel (first results)))))))

;; ── wallet's graph (writ-3pl.5.1.19) ──────────────────────────────────────────────────

(deftest wallets-graph-lands-a-payment-in-paid
  (let [r (spec/check 'writ.spec-demo.wallet-spec {:seed 1 :kernel budget})
        by (into {} (map (juxt :law identity)) (:laws r))]
    (is (= {:graph 'paying :states 2 :edges 1 :status :ok} (first (:graphs r))))
    (testing "paying one out of a funded purse leaves a paid one, by the kernel too"
      (is (= :proved (:status (by 'paying:funded:pay-one))))
      (is (= :kernel-checked (get-in (by 'paying:funded:pay-one) [:kernel :status]))
          (pr-str (by 'paying:funded:pay-one))))
    (is (= :witnessed (:status (by 'paying:funded:pay-one->paid))))))

(deftest a-payment-that-never-empties-the-purse-is-refused
  (let [r (spec/check 'writ.spec-demo.wallet-overdrawn-spec {:seed 1})
        l (first (filter #(= 'paying:funded:pay-one (:law %)) (:laws r)))]
    (is (not (:ok r)))
    (is (= :failed (:status l)) (pr-str l))
    (is (re-find #"`pay-one` returns values outside Unemptied: fix it first; laws that fail because of it: .*paying:funded:pay-one" (:message r))
        (:message r))
    (is (re-find #"fails for\n  p = 1\n" (:message r)) (:message r))
    (is (str/includes? (:message r) "returned 0 for arguments [1]") (:message r)))
  (testing "taken to the kernel anyway, it is not checked"
    (kl/ensure-session!)
    (let [prop '(forall [p Int] (=> (<= 1 p 1000) (<= 1 (writ.spec-demo.wallet/pay-one p) 1000)))
          {:keys [results]} (kl/check-laws 'writ.spec-demo.wallet-overdrawn-spec
                                           [{:law 'paying:funded:pay-one :status :tested :total true :prop prop}]
                                           {} budget)]
      (is (not= :kernel-checked (get-in (first results) [:kernel :status]))
          (pr-str (:kernel (first results)))))
    (testing "and its true twin, landing in a purse that may be empty, is"
      (let [prop '(forall [p Int] (=> (<= 1 p 1000) (<= 0 (writ.spec-demo.wallet/pay-one p) 999)))
            {:keys [results]} (kl/check-laws 'writ.spec-demo.wallet-spec
                                             [{:law 'paying:funded:pay-one :status :tested :total true :prop prop}]
                                             {} budget)]
        (is (= :kernel-checked (get-in (first results) [:kernel :status]))
            (pr-str (:kernel (first results))))))))

;; ── every? over a range of symbolic size (writ-c7d.90) ─────────────────────────────────

(deftest every?-over-a-vectors-indices-is-checked-index-by-index
  (testing "each index below the count is below the count"
    (is (= :checked (:kernel (check 'below (quote (forall [v (Vec Bool)]
                                                    (=> (<= (count v) 2147483647)
                                                        (every? (fn [i] (< i (count v))) (range (count v)))))))))))
  (testing "one index too many is refused"
    (is (= :not-checked (:kernel (check 'one-past (quote (forall [v (Vec Bool)]
                                                           (=> (<= (count v) 2147483647)
                                                               (every? (fn [i] (< i (count v))) (range (inc (count v))))))))))))
  (testing "without the bound the range of a vector past 2147483647 elements is no claim, so it is refused"
    (is (= :not-checked (:kernel (check 'unbounded (quote (forall [v (Vec Bool)]
                                                            (every? (fn [i] (< i (count v))) (range (count v)))))))))))

(deftest not-any?-over-a-vector-reads-its-first-element
  ;; writ-c7d.90, ewd840-n's rank:finish: (not-any? true? v) is `List.any` over the vector's
  ;; list, which the script reads at its first element once the list is split
  (testing "no element true, so the first is not"
    (is (= :checked (:kernel (check 'none-first (quote (forall [v (Vec Bool)]
                                                         (=> (and (pos? (count v)) (not-any? true? v))
                                                             (not (v 0))))))))))
  (testing "some element true says nothing of the first, and is refused"
    (is (= :not-checked (:kernel (check 'some-first (quote (forall [v (Vec Bool)]
                                                             (=> (and (pos? (count v)) (some true? v))
                                                                 (not (v 0)))))))))))

;; ── Int.tdiv / quot & rem forall laws (issue #249) ──────────────────────────────────────

(deftest quot-and-rem-forall-laws-check-and-unsound-twins-are-refused
  (let [std-axioms #{"Classical.choice" "Quot.sound" "propext"}]
    (testing "quot by 1 and -1 over Nat and Int check with only Init axioms"
      (doseq [[nm prop]
              [['quot-1-nat '(forall [a Nat] (= a (quot a 1)))]
               ['quot-1-int '(forall [a Int] (= a (quot a 1)))]
               ['quot-neg1-int '(forall [a Int] (= (- a) (quot a -1)))]
               ['quot-neg-sym '(forall [a Int] (= (quot (- a) 2) (- (quot a 2))))]
               ['quot-neg-div '(forall [a Int] (= (quot a -2) (- (quot a 2))))]]]
        (let [r (check nm prop)]
          (is (= :checked (:kernel r)) (str nm ": " (pr-str r)))
          (is (every? std-axioms (:axioms r)) (str nm " axioms: " (pr-str (:axioms r)))))))
    (testing "division-remainder identity checks over all signed Ints when divisor != 0"
      (doseq [[nm prop]
              [['div-rem '(forall [a Int b Int] (=> (not= b 0) (= a (+ (* b (quot a b)) (rem a b)))))]
               ['div-rem-comm '(forall [a Int b Int] (=> (not= b 0) (= a (+ (* (quot a b) b) (rem a b)))))]
               ['div-rem-neg-a '(forall [a Int b Int] (=> (and (< a 0) (not= b 0)) (= a (+ (* b (quot a b)) (rem a b)))))]
               ['div-rem-neg-b '(forall [a Int b Int] (=> (< b 0) (= a (+ (* b (quot a b)) (rem a b)))))]]]
        (let [r (check nm prop)]
          (is (= :checked (:kernel r)) (str nm ": " (pr-str r)))
          (is (every? std-axioms (:axioms r)) (str nm " axioms: " (pr-str (:axioms r)))))))
    (testing "unsound quot/rem traps are refused"
      (doseq [[nm prop]
              [['trap-quot-2 '(forall [a Int] (= a (quot a 2)))]
               ['trap-div-rem-no-nz '(forall [a Int b Int] (= a (+ (* b (quot a b)) (rem a b))))]
               ['trap-floor-vs-quot '(forall [a Int] (= a (+ (* 2 (quot a 2)) (mod a 2))))]
               ['trap-quot-wrong-sign '(forall [a Int] (= (quot a 2) (quot (- a) 2)))]]]
        (let [r (check nm prop)]
          (is (= :not-checked (:kernel r)) (str nm ": " (pr-str r))))))))
