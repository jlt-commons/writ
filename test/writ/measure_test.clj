(ns writ.measure-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.string :as str]
            [writ.lower :as l]
            [writ.check :as check]
            [writ.measure :as m]
            [writ.solve :as solve]
            [writ.spec :as spec]))

(def ^:private locals '#{n i d})

(defn- ast [form]
  (l/uniquify (binding [l/*locals* locals] (l/lower form))))

(defn- term
  ([form] (term form {}))
  ([form subst]
   (:form (m/term (ast form) (m/context locals subst)))))

(defn- formula [form]
  (:form (m/formula (ast form) (m/context locals {}))))

(deftest integer-measures-translate-to-solver-terms
  (is (= 'n (term 'n)))
  (is (= 3 (term '3)))
  (is (= '[:- n i] (term '(- n i))))
  (is (= '[:neg n] (term '(- n))))
  (is (= '[:+ n i 1] (term '(+ n i 1))))
  (is (= '[:+ n 1] (term '(inc n))))
  (is (= '[:- n 1] (term '(dec n))))
  (is (= '[:+ [:- n 1] [:* 2 i]] (term '(+ (dec n) (* 2 i)))))
  (is (= '[:* 2 i] (term '(* i 2))))
  (is (= '[:* 2 n] (term '(* n 2))))
  (is (= '[:quot n 2] (term '(quot n 2))))
  (is (= '[:mod n 2] (term '(mod n 2))))
  (is (= '[:- n [:* 2 [:quot n 2]]] (term '(rem n 2)))))

(deftest let-aliases-and-actual-arguments-are-followed
  (is (= '[:- [:- n i] 1] (term '(let [d (- n i)] (dec d)))))
  (is (= '[:- [:+ i 1] i]
         (term '(- n i) {'n (ast '(inc i))}))))

(deftest guards-translate-to-solver-formulas
  (is (= '[:<= i n] (formula '(<= i n))))
  (is (= '[:= n 0] (formula '(zero? n))))
  (is (= '[:> n 0] (formula '(pos? n))))
  (is (= '[:< n 0] (formula '(neg? n))))
  (is (= '[:not [:= n i]] (formula '(not= n i))))
  (is (= '[:not [:< i n]] (formula '(not (< i n)))))
  (is (= '[:and [:<= i n] [:< i n]] (formula '(and (<= i n) (< i n)))))
  (is (= '[:or [:= n 0] [:> n 0]] (formula '(or (zero? n) (pos? n))))))

(deftest unsupported-measures-are-rejected
  (doseq [form ['missing '[] '"n" '(* n i) '(quot n 0) '(mod n 0)
                '(rem n 0) '(f n) '(count n)]]
    (is (thrown-with-msg? Exception #"measure" (term form))
        (pr-str form))))

(deftest shadowed-arithmetic-is-not-treated-as-core
  (let [env (m/context '#{n +} {})]
    (is (thrown-with-msg? Exception #"measure"
          (m/term (l/uniquify (binding [l/*locals* '#{n +}] (l/lower '(+ n 1)))) env)))))

(deftest validity-requires-a-replaying-certificate
  (testing "a valid formula and an invalid formula are distinguished"
    (is (= :valid (:result (m/valid? [:>= 'n 'n] {'n :int}))))
    (is (= :invalid (:result (m/valid? [:< 'n 'n] {'n :int})))))
  (testing "an unverified success is not accepted"
    (with-redefs [solve/verify (fn [& _] false)]
      (is (thrown-with-msg? Exception #"certificate"
            (m/valid? [:>= 'n 'n] {'n :int}))))))


(defn- check-error [form]
  (try
    (binding [check/*affine* false
              check/*descend-all* true]
      (check/check-defn form))
    nil
    (catch Throwable e (or (ex-message e) (str e)))))

(deftest explicit-measures-reorder-lexicographic-columns
  (is (nil?
        (check-error
          '(defn flip {:writ/decreases [m n]} [^Nat n ^Nat m]
             (cond
               (zero? m) 0
               (zero? n) (flip 1 (dec m))
               :else (flip (dec n) m)))))))

(deftest computed-measures-prove-recursion-beyond-structural-descent
  (is (nil?
        (check-error
          '(defn walk {:writ/decreases [(- n (* 2 i))]
                       :writ/requires (fn [n i] (<= i n))}
             [^Nat n ^Nat i]
             (if (<= (* 2 (inc i)) n) (walk n (inc i)) 0))))))

(deftest explicit-measures-apply-to-function-level-recur
  (is (nil?
        (check-error
          '(defn walk {:writ/decreases [(- n i)]
                       :writ/requires (fn [n i] (<= i n))}
             [^Nat n ^Nat i]
             (if (< i n) (recur n (inc i)) 0))))))

(deftest non-decreasing-and-negative-measures-are-rejected
  (doseq [form ['(defn f {:writ/decreases [n]} [^Nat n] (f n))
                '(defn f {:writ/decreases [n]} [^Nat n] (f (inc n)))
                '(defn f {:writ/decreases [(- n 2)]} [^Nat n]
                   (if (pos? n) (f (dec n)) 0))]]
    (is (re-find #"does not decrease" (check-error form))
        (pr-str form))))

(deftest computed-measure-needs-a-provable-guard
  (let [m (check-error
            '(defn walk {:writ/decreases [(- n i)]} [^Nat n ^Nat i]
               (walk n (inc i))))]
    (is (re-find #"does not decrease" m))
    (is (re-find #"walk" m))))

(deftest recursive-calls-must-preserve-requires
  (let [m (check-error
            '(defn f {:writ/decreases [n]
                      :writ/requires (fn [n] (= n 1))}
               [^Int n]
               (f 0)))]
    (is (re-find #"requires" m))
    (is (re-find #"n" m))))

(deftest unsupported-measures-fail-even-without-recursion
  (is (re-find #"unsupported termination measure"
               (check-error '(defn f {:writ/decreases [(count n)]} [^Nat n] n)))))

(deftest nested-loops-keep-the-structural-rule
  (is (re-find #"does not descend"
               (check-error
                 '(defn f {:writ/decreases [n]} [^Nat n]
                    (loop [i n]
                      (if (pos? i) (recur i) 0)))))))


(deftest solver-unknown-fails-closed
  (with-redefs [m/valid? (fn [& _] {:result :unknown :reason "test budget"})]
    (is (re-find #"could not prove it.*test budget"
                 (check-error
                   '(defn f {:writ/decreases [n]} [^Nat n]
                      (if (pos? n) (f (dec n)) 0)))))))

(deftest invalid-measure-reports-the-substitution-and-model
  (let [m (check-error
            '(defn walk {:writ/decreases [(- n i)]} [^Nat n ^Nat i]
               (walk n (inc i))))]
    (is (re-find #"does not decrease \[\(- n i\)\]" m))
    (is (re-find #"substituted" m))
    (is (re-find #"counterexample.*n.*i" m))))


(deftest public-decreases-spec-checks-a-real-implementation
  (let [r (spec/check 'writ.spec-demo.measured-parity-spec
                      {:seed 42 :trials 100 :parallel false})]
    (is (:ok r) (:message r))
    (is (str/includes? (spec/plan 'writ.spec-demo.measured-parity-spec)
                       "decreases: [(- n (* 2 i))]"))))

(deftest a-measure-no-guard-gives-must-be-written
  (testing "not= says nothing of which way i goes"
    (let [r (spec/check 'writ.spec-demo.measured-upto-bare-spec {:seed 42 :parallel false})]
      (is (not (:ok r)))
      (is (re-find #"does not descend" (get-in r [:static :error] "")))))
  (testing "with the measure and the :requires that bounds it"
    (let [r (spec/check 'writ.spec-demo.measured-upto-spec {:seed 42 :parallel false})]
      (is (:ok r) (:message r)))))

(deftest public-decreases-spec-rejects-a-broken-recursive-contract
  (let [r (spec/check 'writ.spec-demo.measured-parity-spec
                      {:target 'writ.spec-demo.measured-parity-increasing
                       :seed 42 :parallel false})]
    (is (not (:ok r)))
    (is (re-find #"does not preserve its :requires" (get-in r [:static :error])))))

(deftest termination-evidence-does-not-replace-behavioral-laws
  (let [r (spec/check 'writ.spec-demo.measured-parity-spec
                      {:target 'writ.spec-demo.measured-parity-wrong
                       :seed 42 :parallel false})]
    (is (:ok (:static r)) (:message r))
    (is (not (:ok r)))
    (is (re-find #"parity" (:message r)))))


(deftest requires-binders-are-positional-not-implementation-names
  (testing "swapped names cannot make an equal-measure call vacuous"
    (is (re-find #"does not decrease"
                 (check-error
                   '(defn f {:writ/decreases [n]
                             :writ/requires (fn [n i] (< n i))}
                      [^Nat i ^Nat n]
                      (if (< i n) (f i n) 0))))))
  (testing "disjoint contract names work in the public spec"
    (let [r (spec/check 'writ.spec-demo.measured-parity-spec
                        {:seed 42 :trials 20 :parallel false})]
      (is (:ok r) (:message r)))))

(deftest aliases-keep-recursive-argument-substitution
  (is (= '[:- [:- [:+ n 100] [:+ i 1]] 1]
         (term '(let [d (- n i)] (dec d))
               {'n (ast '(+ n 100)) 'i (ast '(inc i))})))
  (is (re-find #"does not decrease"
               (check-error
                 '(defn f {:writ/decreases [(let [d n] (- d i))]
                           :writ/requires (fn [n i] (< i n))}
                    [^Nat n ^Nat i]
                    (if (< i n) (f (+ n 100) (inc i)) 0))))))

(deftest boolean-requires-use-the-recursive-argument
  (is (re-find #"requires"
               (check-error
                 '(defn f {:writ/decreases [n]
                           :writ/requires (fn [b n] b)}
                    [^Bool b ^Nat n]
                    (if b
                      (if (pos? n) (f false (dec n)) 0)
                      (f false n)))))))

(deftest local-fn-recur-never-uses-the-outer-measure
  (is (re-find #"does not descend"
               (check-error
                 '(defn outer {:writ/decreases [n]} [^Nat n]
                    ((fn [x]
                       (if (pos? n) (recur (dec n)) 0))
                     0)))))
  (is (nil?
        (check-error
          '(defn outer {:writ/decreases [n]} [^Nat n]
             ((fn [x]
                (if (pos? x) (recur (dec x)) 0))
              n))))))

(deftest measures-require-integer-parameters
  (is (re-find #"integer"
               (check-error '(defn f {:writ/decreases [s]} [^String s] s))))
  (is (re-find #"integer|does not decrease"
               (check-error
                 '(defn zeno {:writ/decreases [x]} [^Double x]
                    (if (< 0 x 1) (zeno x) 0))))))

(deftest nat-assumptions-are-preserved-across-recur
  (testing "a nested loop local is not assumed Nat from its initializer"
    (is (re-find #"does not decrease"
                 (check-error
                   '(defn f {:writ/decreases [n]} [^Nat n]
                      (loop [j n i n]
                        (if (pos? j)
                          (recur (dec j) -1)
                          (if (< i 0) (f n) 0))))))))
  (testing "function-level recur proves every next Nat argument nonnegative"
    (is (re-find #"nonnegative|Nat"
                 (check-error
                   '(defn f {:writ/decreases [n]} [^Nat n ^Nat m]
                      (if (pos? n)
                        (recur (dec n) -1)
                        (if (< m 0) (recur n m) 0))))))))


;; --- measures read off guards ------------------------------------------------

(deftest a-guard-read-measure-proves-recursion-with-no-annotation
  (is (nil? (check-error
              '(defn walk [^Nat n ^Nat i] (if (< i n) (walk n (+ i 2)) 0)))))
  (is (nil? (check-error
              '(defn walk [^Nat n ^Nat i] (if (<= (* 2 (inc i)) n) (walk n (inc i)) 0)))))
  (is (nil? (check-error
              '(defn walk [^Int lo ^Int hi] (if (< lo hi) (walk (inc lo) (dec hi)) lo))))))

(deftest no-guard-read-measure-keeps-the-structural-error
  (let [m (check-error '(defn walk [^Nat n ^Nat i] (if (< i n) (walk n i) 0)))]
    (is (re-find #"does not descend" m))
    (is (re-find #":decreases measure" m)))
  (is (re-find #"does not descend"
               (check-error '(defn walk [n i] (if (< i n) (walk n (+ i 2)) 0))))
      "untyped parameters are not assumed to be integers"))

(deftest an-inferred-measure-must-keep-nat-arguments-nonnegative
  ;; (inc n) decreases here, but n = 1 calls f with -1, which never stops
  (is (re-find #"does not descend"
               (check-error '(defn f [^Nat n] (if (zero? n) 0 (f (dec (dec n)))))))))

;; --- a conditional measure (writ-6yd.7) ----------------------------------------------

(def ^:private bounce
  '(defn bounce [^Nat n ^Int i]
     (cond
       (< i n) (bounce n (inc i))
       (> i n) (bounce n (dec i))
       :else i)))

(defn- with-measure [form d]
  (let [[h nm & more] form] (apply list h nm {:writ/decreases d} more)))

(deftest a-conditional-measure-reads-as-one-measure
  (testing "each element an if over the clauses' tests, padded with 0"
    (is (= '[(if (< i n) (- n i) (- i n))]
           (m/elements '(cond (< i n) [(- n i)] :else [(- i n)]))))
    (is (= '[(if (< i n) (- n i) (if (> i n) i n)) (if (< i n) 0 (if (> i n) 1 0))]
           (m/elements '(cond (< i n) [(- n i)] (> i n) [i 1] :else [n])))))
  (testing "the solver reads it exactly"
    (is (= '[:ite [:< i n] [:- n i] [:- i n]] (term '(if (< i n) (- n i) (- i n))))))
  (testing "a vector is as it was"
    (is (= '[n i] (m/elements '[n i])))))

(deftest a-conditional-measure-is-checked-as-it-loads
  (doseq [[d why] [['(cond (< i n) [(- n i)]) #"two clauses at least"]
                   ['(cond (< i n) [(- n i)] (> i n) [i]) #"last clause is :else"]
                   ['(cond (< i n) [] :else [i]) #"nonempty vector"]
                   ['(cond :else [n] :else [i]) #"only a conditional measure's last clause"]
                   ['(+ n i) #"a vector of measures, \[m \.\.\.\], or a conditional one"]]]
    (is (re-find why (str (check-error (with-measure bounce d)))) (pr-str d))))

(deftest a-fn-that-terminates-only-by-a-conditional-measure
  (testing "no one measure of its guards does"
    (is (re-find #"does not descend|does not decrease" (str (check-error bounce)))))
  (testing "the distance to n, by side, does"
    (is (nil? (check-error (with-measure bounce '(cond (< i n) [(- n i)] :else [(- i n)]))))))
  (testing "a wrong one is refused, naming the clause at each end"
    (let [msg (check-error (with-measure bounce '(cond (< i n) [(- n i)] :else [i])))]
      (is (re-find #"does not decrease \(cond" msg) msg)
      (is (re-find #"counterexample" msg) msg)
      (is (re-find #"the caller's measure is the clause \(< i n\) \[\(- n i\)\] and the call's :else \[i\]" msg) msg)))
  (testing "nor may one clause pass to another that is no smaller"
    (is (re-find #"does not decrease"
                 (str (check-error (with-measure bounce '(cond (< i n) [(- n i)] (> i n) [(- i n)] :else [(+ n 1)])))))))
  (testing "in a spec"
    (let [r (spec/check 'writ.spec-demo.measured-bounce-spec {:seed 42 :trials 100 :parallel false})]
      (is (:ok r) (:message r))
      (is (str/includes? (spec/plan 'writ.spec-demo.measured-bounce-spec)
                         "decreases: (cond (< i n) [(- n i)] :else [(- i n)])")))
    (let [r (spec/check 'writ.spec-demo.measured-bounce-wrong-spec {:seed 42 :trials 100 :parallel false})]
      (is (not (:ok r)))
      (is (re-find #"does not decrease" (get-in r [:static :error] "")) (:message r)))))

(deftest a-conditional-measure-past-the-solver-is-a-law
  (testing "a clause outside the linear fragment makes f:decreases:N laws over the whole measure"
    (let [[ob] (binding [check/*decreases-via* #{'bounce}]
                 (let [obs (atom [])]
                   (binding [check/*decreases-obligations* obs]
                     (check-error (with-measure bounce '(cond (< i n) [(- n i)] :else [(- i n)]))))
                   @obs))]
      (is (= '[(if (< i n) (- n i) (- i n))] (:measures ob)) (pr-str ob)))))
