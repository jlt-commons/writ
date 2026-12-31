(ns writ.prove-test
  "The prover: its rules agree with the runtime, its model keeps the
  distinctions Clojure makes, and it proves laws from the code."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.java.io]
            [writ.book]
            [writ.spec :as spec]
            [writ.prove :as prover]
            [writ.prove.term :as t]
            [writ.prove.rewrite :as rw]))

(defn- norm
  ([x] (norm {} x))
  ([opts x] (rw/normalize (rw/context opts) x)))

;; --- phase 0: the rules agree with the runtime ------------------------------

(deftest every-pattern-rule-agrees-with-the-runtime
  (let [r (rw/self-test)]
    (is (:ok r) (pr-str (:failures r)))
    (is (<= 35 (:checked r)))))

(deftest a-wrong-rule-is-caught-by-the-self-test
  ;; (rest nil) is (), not nil
  (let [r (rw/self-test '[[rest-nil-wrong [:call rest [:nil]] [:nil]]] 100 42)]
    (is (not (:ok r)))
    (is (= 'rest-nil-wrong (:rule (first (:failures r)))))))

(deftest the-normaliser-agrees-with-the-runtime-on-closed-terms
  (let [r (rw/ground-check 400 42)]
    (is (:ok r) (pr-str (:counterexample r)))))

;; --- the model keeps Clojure's distinctions ---------------------------------

(deftest nil-and-empty-are-different-values
  (is (= [:lit false] (norm [:call '= [:nil] [:sq [:enil]]])))
  (is (= [:sq [:enil]] (norm [:call 'rest [:nil]])) "rest is never nil")
  (is (= [:nil] (norm [:call 'next (t/seq-term [[:lit 1]])])) "next of one element is nil")
  (is (= [:nil] (norm [:call 'seq [:sq [:enil]]]))))

(deftest equality-follows-clojure
  (testing "sequentials compare element by element, whatever their kind"
    (is (= [:lit true] (norm [:call '= (t/value->term [1 2]) (t/value->term '(1 2))]))))
  (testing "an integer never equals a float"
    (is (= [:lit false] (norm [:call '= [:lit 1] [:lit 1.0]]))))
  (testing "a term is = to itself unless a NaN can be inside: a law's values hold none, a computed float may"
    (is (= [:lit true] (norm {:types {'xs '(List Nat)}} [:call '= 'xs 'xs])))
    (is (= [:lit true] (norm {:types {'xs '(List Double)}} [:call '= 'xs 'xs])))
    (let [half [:call 'map [:fn '[y] [:call '* 'y [:lit 0.5]]] 'xs]]
      (is (= '= (second (norm {:types {'xs '(List Double)}} [:call '= half half])))))))

(deftest integers-are-exact-and-floats-get-no-algebra
  (let [ctx {:types {'a 'Nat 'b 'Nat}}]
    (is (= (norm ctx [:call '+ 'a 'b]) (norm ctx [:call '+ 'b 'a])) "+ commutes on integers")
    (is (= [:lit true] (norm ctx [:call '<= [:lit 0] 'a])) "a Nat is not negative")
    (is (= [:lit false] (norm ctx [:call '< 'a 'a]))))
  (testing "untyped operands stay as they are"
    (is (= [:call '+ 'x 'y] (norm [:call '+ 'x 'y])))))

;; --- phase 1: laws proved from the code ---------------------------------------

(defn- law-result [report nm]
  (first (filter #(= nm (:law %)) (:laws report))))

(deftest insert-adds-is-proved-by-induction
  (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42})
        l (law-result r 'insert-adds)]
    (is (:ok r) (:message r))
    (is (= :proved (:status l)) (pr-str l))
    (is (re-find #"by induction on xs" (str (:proof l))))
    (testing "a proved law was still run"
      (is (= 100 (:trials l))))))

(deftest a-tree-law-is-proved-by-induction-on-the-datatype
  (let [r (spec/check 'writ.spec-demo.tree-spec {:seed 42})
        l (law-result r 'size-counts)]
    (is (:ok r) (:message r))
    (is (= :proved (:status l)) (pr-str l))
    (is (re-find #"by induction on t" (str (:proof l))))))

(deftest laws-outside-the-model-stay-tested-with-a-reason
  (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42})]
    (is (= :tested (:status (law-result r 'smallest-first))))
    (is (string? (:unproved (law-result r 'smallest-first))))))

(deftest a-false-law-is-never-proved
  (testing "insert-adds is false when insert drops duplicates"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :target 'writ.spec-demo.sort-dedup})]
      (is (= :failed (:status (law-result r 'insert-adds))))
      (is (not-any? :prover-bug (:laws r)))))
  (testing "on every broken sort, no law is both proved and refuted"
    (doseq [target '[writ.spec-demo.sort-desc writ.spec-demo.sort-conj writ.spec-demo.sort-identity]]
      (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :target target})]
        (is (not-any? :prover-bug (:laws r)) (str target)))))
  (testing "insert-adds still holds when the order is flipped, and is proved"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :target 'writ.spec-demo.sort-desc})]
      (is (= :proved (:status (law-result r 'insert-adds)))))))

(deftest proving-can-be-turned-off
  (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :prove false})]
    (is (= :tested (:status (law-result r 'insert-adds))))))

(deftest the-prover-reads-the-code-it-proves
  (require 'writ.spec-demo.sort)
  (let [[defs] (prover/definitions [['writ.spec-demo.sort
                                     (writ.book/read-forms (clojure.java.io/resource "writ/spec_demo/sort.clj"))]])
        f (get defs 'writ.spec-demo.sort/insert)]
    (testing "a translated definition computes what the fn computes"
      (doseq [[x xs] [[3 '(1 2 5)] [0 []] [9 [1 9 12]] [4 nil]]]
        (is (= ((resolve 'writ.spec-demo.sort/insert) x xs)
               (t/evaluate (:body f) {'x x 'xs xs})))))
    (is (:recursive? f))))

(deftest a-fact-can-settle-a-comparison-false
  ;; from 0 <= x - h - 1 (h < x), 0 <= h - x (x <= h) must come out false
  (let [ctx (rw/assume (rw/context {:types '{x Nat h Nat}})
                       [:le [:lin -1 '[[h -1] [x 1]]]] true)]
    (is (false? (rw/decide ctx [:le [:lin 0 '[[h 1] [x -1]]]])))))

;; --- soundness ----------------------------------------------------------------

(deftest an-assumed-test-is-a-value-only-when-it-is-a-boolean
  (testing "(seq xs) assumed truthy is not true"
    (is (not= [:lit true]
              (norm {:types '{xs (List Int)}}
                    [:if [:call 'seq 'xs] [:call '= [:call 'seq 'xs] [:lit true]] [:lit true]]))))
  (testing "(first xs) assumed falsy may be nil, not false"
    (is (not= [:lit true]
              (norm {:types '{xs (List Bool)}}
                    [:if [:call 'first 'xs] [:lit true] [:call '= [:call 'first 'xs] [:lit false]]]))))
  (testing "a boolean test is still its assumed value"
    (is (= [:lit true]
           (norm {:types '{xs (List Int)}}
                 [:if [:call 'empty? 'xs] [:call '= [:call 'empty? 'xs] [:lit true]] [:lit true]])))))

(deftest substitution-does-not-capture
  (let [f (t/subst [:fn '[a] [:call '+ 'a 'b]] {'b 'a})]
    (is (= 11 (t/evaluate [:ap f [:lit 10]] {'a 1})))))

(deftest substitution-leaves-quoted-symbols-alone
  (is (= [:lit 'x] (t/subst [:lit 'x] {'x [:lit 1]})))
  (is (= [:call '= [:lit 'x] [:lit 1]] (t/subst [:call '= [:lit 'x] 'x] {'x [:lit 1]}))))

(deftest a-recursive-datatype-is-float-free
  (let [ctx (rw/context {:tenv '{Tree {:ctors {Leaf {:fields []} Node {:fields [Tree Nat Tree]}}}}
                         :types '{t Tree}})
        r (deref (future (rw/float-free? ctx 't)) 5000 ::timeout)]
    (is (true? r))))

(deftest nth-of-nil-is-nil
  (is (= [:nil] (norm [:call 'nth [:nil] [:lit 0]])))
  (is (= [:nil] (norm [:call 'nth [:nil] [:lit -1]])))
  (is (= [:lit :d] (norm [:call 'nth [:nil] [:lit 3] [:lit :d]]))))

;; --- phase 2: core fns as values ------------------------------------------------

(deftest a-core-fn-can-be-a-value
  (let [ctx (writ.prove.translate/context {})
        tm #(writ.prove.translate/lower-term ctx '[xs] %)]
    (is (= [:call 'apply [:cfn '<=] 'xs] (tm '(apply <= xs))))
    (is (= [:call 'filter [:cfn 'odd?] 'xs] (tm '(filter odd? xs))))))

(deftest apply-of-a-comparison-walks-the-list
  (is (= [:lit true] (norm [:call 'apply [:cfn '<=] (t/value->term [1 2 2 5])])))
  (is (= [:lit false] (norm [:call 'apply [:cfn '<] (t/value->term [1 2 2 5])])))
  (is (= [:lit 10] (norm [:call 'apply [:cfn '+] (t/value->term [1 2 3 4])])))
  (testing "on two unknowns it is the comparison"
    (is (= (norm {:types '{a Nat b Nat}} [:call '<= 'a 'b])
           (norm {:types '{a Nat b Nat}} [:call 'apply [:cfn '<=] [:sq [:econs 'a [:econs 'b [:enil]]]]]))))
  (testing "applying a core fn value calls it"
    (is (= [:lit 4] (norm [:ap [:cfn 'inc] [:lit 3]])))))

(deftest apply-rules-agree-with-the-runtime
  (let [r (rw/self-test (filter #(re-find #"^apply" (name (first %))) rw/pattern-rules) 200 42)]
    (is (:ok r) (pr-str (:failures r)))
    (is (<= 10 (:checked r)))))

(deftest sort-and-distinct-are-modelled-on-integer-lists
  (testing "the model computes what sort and distinct compute"
    (let [r (rw/model-check 300 42)]
      (is (:ok r) (pr-str (:counterexample r)))))
  (testing "on a list of integers, sorting is inserting each element in turn"
    (is (= 'reduce (second (norm {:types '{xs (List Nat)}} [:call 'sort [:call 'distinct 'xs]]))))
    (is (= 'reduce (second (norm {:types '{xs (List Int)}} [:call 'sort 'xs])))))
  (testing "on two unknown integers it is the comparison"
    (let [x (norm {:types '{a Nat b Nat}} [:call 'sort [:call 'distinct (t/seq-term '[a b])]])]
      (doseq [[a b] [[1 2] [2 1] [3 3] [0 7]]]
        (is (= (sort (distinct [a b])) (t/evaluate x {'a a 'b b}))))))
  (testing "elements that may be floats or strings are left alone"
    (is (= [:call 'sort 'xs] (norm {:types '{xs (List Double)}} [:call 'sort 'xs])))
    (is (= [:call 'sort [:call 'distinct 'xs]] (norm [:call 'sort [:call 'distinct 'xs]])))))

(deftest filter-and-every-walk-a-concatenation
  (let [ctx {:types '{a {:writ/elems Nat} b {:writ/elems Nat}}}
        f [:fn '[y] [:call 'odd? 'y]]]
    (is (= (norm ctx [:sq [:eapp [:elems [:call 'filter f [:sq 'a]]] [:elems [:call 'filter f [:sq 'b]]]]])
           (norm ctx [:call 'filter f [:sq [:eapp 'a 'b]]])))
    (is (= (norm ctx [:if [:call 'every? f [:sq 'a]] [:call 'every? f [:sq 'b]] [:lit false]])
           (norm ctx [:call 'every? f [:sq [:eapp 'a 'b]]]))))
  (let [r (rw/self-test (filter #(re-find #"-app$" (name (first %))) rw/pattern-rules) 200 42)]
    (is (:ok r) (pr-str (:failures r)))
    (is (= 3 (:checked r)))))

(deftest comparisons-follow-from-chains-of-facts
  ;; a <= b, b <= c, c <= d  gives  a <= d, and settles d < a false
  (let [le (fn [x y] [:le [:lin 0 [[y 1] [x -1]]]])
        ctx (reduce (fn [c f] (rw/assume c f true))
                    (rw/context {:types '{a Int b Int c Int d Int}})
                    [(le 'a 'b) (le 'b 'c) (le 'c 'd)])]
    (is (true? (rw/decide ctx (le 'a 'd))))
    (is (false? (rw/decide ctx [:le [:lin -1 '[[a 1] [d -1]]]])))
    (is (nil? (rw/decide ctx (le 'd 'a))) "d <= a is open")
    (testing "integers: 2x >= 1 means x >= 1"
      (let [ctx (rw/assume (rw/context {:types '{x Int}}) [:le [:lin -1 '[[x 2]]]] true)]
        (is (true? (rw/decide ctx [:le [:lin -1 '[[x 1]]]])))))))

;; --- phase 2: case analysis and lemmas --------------------------------------------

(deftest insert-keeps-sorted-is-proved-by-looking-at-the-tail
  (let [l (law-result (spec/check 'writ.spec-demo.sort-spec {:seed 42}) 'insert-keeps-sorted)]
    (is (= :proved (:status l)) (pr-str l))
    (is (re-find #"by induction on xs" (:proof l)))
    (is (re-find #"cases on xs-t" (:proof l)))))

(deftest sorted-cites-insert-keeps-sorted
  (let [l (law-result (spec/check 'writ.spec-demo.sort-spec {:seed 42}) 'sorted)]
    (is (= :proved (:status l)) (pr-str l))
    (is (= '[insert-keeps-sorted] (:lemmas l)))
    (is (re-find #"citing insert-keeps-sorted" (:proof l)))))

(deftest a-law-only-tested-is-never-a-lemma
  (testing "with insert-keeps-sorted refuted, sorted cannot cite it"
    (let [r (spec/check 'writ.spec-demo.sort-spec {:seed 42 :target 'writ.spec-demo.sort-desc})]
      (is (not= :proved (:status (law-result r 'insert-keeps-sorted))))
      (is (not= :proved (:status (law-result r 'sorted))))
      (is (not-any? :prover-bug (:laws r))))))

(deftest a-fn-name-is-not-a-variable
  (is (= '#{x} (t/vars [:call 'count [:app 'my/f 'x]])))
  (is (= [:call 'count [:lit 1]] (t/subst [:call 'count 'count] '{count [:lit 1]}))))

(deftest a-call-on-an-if-is-an-if-of-calls
  (let [ctx {:types '{a Nat b Nat}}
        c [:call '<= 'a 'b]
        n (norm ctx [:call 'count [:if c (t/value->term [1 2]) (t/value->term [1])]])]
    (is (= :if (first n)))
    (is (= [:lit 2] (nth n 2)))
    (is (= [:lit 1] (nth n 3)))))

(deftest permutation-is-proved-by-generalising-the-recursive-call
  (let [l (law-result (spec/check 'writ.spec-demo.sort-spec {:seed 42}) 'permutation)]
    (is (= :proved (:status l)) (pr-str l))
    (is (re-find #"generalising \(isort xs-t\)" (:proof l)))))

;; --- loops ----------------------------------------------------------------------

(defn- run-def
  "Run translated definition q on args, its calls to other translated
  definitions run the same way."
  [defs q args]
  (let [{:keys [params body]} (get defs q)]
    (t/evaluate body (zipmap params args)
                (fn [n] (if (contains? defs n)
                          (delay (fn [& as] (run-def defs n as)))
                          (resolve n))))))

(deftest a-loop-is-a-local-recursive-definition
  (require 'writ.spec-demo.total)
  (let [[defs] (prover/definitions [['writ.spec-demo.total
                                     (writ.book/read-forms (clojure.java.io/resource "writ/spec_demo/total.clj"))]])
        f (get defs 'writ.spec-demo.total/total)]
    (is (nil? (:outside f)) (pr-str f))
    (testing "the translation computes what the fn computes"
      (doseq [xs ['() [3] '(1 2 3) nil]]
        (is (= ((resolve 'writ.spec-demo.total/total) xs)
               (run-def defs 'writ.spec-demo.total/total [xs]))))))
  (let [l (law-result (spec/check 'writ.spec-demo.total-spec {:seed 42 :adequacy false}) 'total-of-two)]
    (is (= :proved (:status l)) (pr-str l))))

(deftest reduce-folds-a-list
  (let [plus [:fn '[a b] [:call '+ 'a 'b]]]
    (is (= [:lit 6] (norm [:call 'reduce plus [:lit 0] (t/value->term [1 2 3])])))
    (is (= [:lit 0] (norm [:call 'reduce plus [:lit 0] [:nil]])))
    (testing "over concatenated colls it folds one after the other"
      (is (= (norm {:types '{xs {:writ/elems Nat} ys {:writ/elems Nat}}}
                   [:call 'reduce plus [:call 'reduce plus [:lit 0] [:sq 'xs]] [:sq 'ys]])
             (norm {:types '{xs {:writ/elems Nat} ys {:writ/elems Nat}}}
                   [:call 'reduce plus [:lit 0] [:sq [:eapp 'xs 'ys]]]))))
    (testing "a fn that may return reduced is not unrolled"
      (is (= :call (first (norm [:call 'reduce [:fn '[a b] [:ap 'g 'a 'b]] [:lit 0]
                                 (t/value->term [1 2])])))))))

;; --- phase 3: folds and accumulators --------------------------------------------

(deftest a-fold-into-an-accumulator-is-proved-by-generalising-it
  (let [r (spec/check 'writ.spec-demo.total-spec {:seed 42})]
    (is (:ok r) (:message r))
    (doseq [nm '[total-sums size-counts reduce-sums]]
      (let [l (law-result r nm)]
        (is (= :proved (:status l)) (pr-str l))
        (is (re-find #"generalising the accumulator of" (:proof l)) (pr-str l))
        (is (not-any? '#{accumulator-adds accumulator-is-an-integer} (:lemmas l)))))
    (testing "a reduce over concatenated colls, proved in the first pass, before reduce-sums can be cited"
      (is (= :proved (:status (law-result r 'reduce-appends))))
      (is (every? #{'reduce-sums} (:lemmas (law-result r 'reduce-appends)))))))

(deftest a-broken-fold-is-never-proved
  (let [r (spec/check 'writ.spec-demo.total-spec {:seed 42 :target 'writ.spec-demo.total-bad})]
    (doseq [nm '[total-sums size-counts reduce-sums]]
      (is (= :failed (:status (law-result r nm))) (str nm)))
    (is (not-any? :prover-bug (:laws r)))))

;; --- the proof checker --------------------------------------------------------------

(defn- law-input [spec-ns nm]
  (require spec-ns)
  (let [e (get @spec/registry spec-ns)
        target (:target e)
        _ (require target)
        l (first (filter #(= nm (:name %)) (:laws e)))
        qp (#'writ.spec.laws/qualify (#'spec/desugar (:prop l)) #{} (set (keys (ns-publics (the-ns target))))
                           (set (keys (ns-interns (the-ns spec-ns)))) target spec-ns)
        [defs own] (prover/definitions [[target (writ.book/read-forms (#'writ.spec.surface/source-url target))]
                                        [spec-ns (writ.book/read-forms (#'writ.spec.surface/source-url spec-ns))]])
        [bs body] (writ.prove.scheme/split-foralls qp)
        refs (writ.spec.static/refines-of e)
        rets (into {} (for [[f sig] (:anns e)] [(symbol (str target) (str f)) (writ.spec.static/erase (:ret sig) refs)]))]
    {:law {:prop qp :defs defs :own own :target target :tenv (#'writ.spec.plan/tenv-of (:data e)) :rets rets}
     :opts {:defs defs :tenv (#'writ.spec.plan/tenv-of (:data e))
            :types (into {} (map (fn [[x ty]] [x (writ.prove.scheme/plain ty)])) bs)
            :fuel 20000 :lemmas [] :rets rets}
     :goal (writ.prove.scheme/goal (writ.prove.translate/context own) (mapv first bs) body)}))

(deftest every-proof-is-replayed-by-the-checker
  (let [{:keys [law opts goal]} (law-input 'writ.spec-demo.sort-spec 'insert-keeps-sorted)
        r (prover/prove-law law)]
    (is (:proved r))
    (is (:ok (writ.prove.check/check-proof opts goal (:trace r))))
    (testing "a proof with a case left out is rejected"
      (let [bad (update-in (:trace r) [:cases] pop)]
        (is (re-find #"the cases of `xs` are" (:reason (writ.prove.check/check-proof opts goal bad))))))
    (testing "a goal claimed closed by rewriting that is not"
      (let [bad (assoc-in (:trace r) [:cases 2 :proof 0] {:by :rewriting})]
        (is (re-find #"does not rewrite to true" (:reason (writ.prove.check/check-proof opts goal bad))))))
    (testing "a split that proves only one side"
      (is (not (:ok (writ.prove.check/check-proof opts goal
                                                  (assoc-in (:trace r) [:cases 2 :proof 0 :else]
                                                            {:by :rewriting}))))))
    (testing "induction on a variable at the wrong type"
      (is (re-find #"induction on `xs`"
                   (:reason (writ.prove.check/check-proof opts goal (assoc (:trace r) :ty '(List Int))))))))
  (testing "a generalisation and an accumulator replay too"
    (doseq [[sp nm] '[[writ.spec-demo.sort-spec permutation] [writ.spec-demo.total-spec size-counts]]]
      (let [{:keys [law opts goal]} (law-input sp nm)
            r (prover/prove-law law)]
        (is (:proved r) (str nm))
        (is (:ok (writ.prove.check/check-proof opts goal (:trace r))) (str nm))))))

;; --- a hypothesis that varies ----------------------------------------------------------

(def ^:private fold-prop
  '(forall [xs (List Nat)]
     (forall [acc (List Nat)]
       (= (count (reduce (fn [a v] (cons v a)) acc xs)) (+ (count acc) (count xs))))))

(deftest a-varying-hypothesis-is-replayed-by-the-checker
  (let [law {:prop fold-prop :defs {} :tenv {} :target 'none :own {} :lemma true
             :hint {:induct 'xs :vary '[acc] :strategy :induction}}
        r (prover/prove-law law)
        [bs body] (writ.prove.scheme/split-foralls fold-prop)
        recs (writ.prove.scheme/recognizers {} (map second bs))
        opts {:defs (:defs recs) :tenv {} :types (into {} bs) :fuel 20000 :lemmas [] :recognizers recs}
        goal (writ.prove.scheme/goal (writ.prove.translate/context {}) (mapv first bs) body)]
    (is (:proved r) (pr-str r))
    (testing "without its recognizers the checker can't show acc's instance is a list"
      (is (not (:ok (writ.prove.check/check-proof (dissoc opts :recognizers) goal (:trace r))))))
    (is (= '{acc (List Nat)} (:vary (:trace r))))
    (is (:ok (writ.prove.check/check-proof opts goal (:trace r))))
    (testing "the fold is not proved with the accumulator held fixed"
      (is (not (:proved (prover/prove-law (assoc-in law [:hint :vary] nil))))))
    (testing "the checker rebuilds the hypothesis the trace names, and no other"
      (is (not (:ok (writ.prove.check/check-proof opts goal (dissoc (:trace r) :vary)))))
      (is (re-find #"cannot vary"
                   (:reason (writ.prove.check/check-proof opts goal (assoc (:trace r) :vary '{acc (List Int)})))))
      (is (re-find #"cannot vary"
                   (:reason (writ.prove.check/check-proof opts goal (assoc (:trace r) :vary '{xs (List Nat)}))))))))

;; --- a lemma holds only at its own types ------------------------------------------

(def ^:private tree-tenv
  '{Tree {:arity 0 :params [] :ctors {Leaf {:fields []} Node {:fields [Tree Nat Tree]}}}})

(defn- run-recognizer
  "Evaluate recognizer `nm` of `recs` on value v, as the runtime would."
  [recs nm v]
  (letfn [(res [q] (delay (fn [x] (let [d (get-in recs [:defs q])]
                                    (t/evaluate (:body d) {(first (:params d)) x} res)))))]
    (try (boolean (t/evaluate [:app nm 'v] {'v v} res)) (catch Throwable _ false))))

(deftest a-recognizer-accepts-what-the-type-checks
  (let [recs (writ.prove.scheme/recognizers tree-tenv '[Tree (List Nat) (Vec Int)])
        vecs (fn vecs [v] (cond (map-entry? v) v (sequential? v) (mapv vecs v) :else v))
        junk [nil [] () [:Leaf] [:Leaf 1] [:Node [:Leaf] 3 [:Leaf]] [:Node [:Leaf] -3 [:Leaf]]
              [:Node [:Leaf] 3] '(:Node (:Leaf) 2 (:Leaf)) [1 2] [-1] ["a"] "ab" 5 {:a 1} [nil]]]
    (doseq [ty '[Tree (List Nat) (Vec Int)]
            :let [nm (get-in recs [:names ty])]]
      (is (symbol? nm) (str ty))
      (testing (str "every value of " ty " is recognised")
        (doseq [v (spec/sample ty tree-tenv 30)]
          (is (run-recognizer recs nm v) (pr-str [ty v]))))
      (testing (str "what is recognised as " ty " is one, lists read as vectors")
        (doseq [v junk :when (run-recognizer recs nm v)]
          (is (spec/conforms? ty (vecs v) tree-tenv) (pr-str [ty v])))))))

(deftest a-lemma-instance-must-have-the-lemmas-types
  (let [recs (writ.prove.scheme/recognizers tree-tenv '[Tree])
        rule (fn [ty] {:name 'l :vars '#{?a} :types {'?a ty} :lhs [:app 'f '?a] :rhs [:lit 1]})
        rw (fn [ty types x] (rw/normalize (rw/context {:types types :lemmas [(rule ty)]
                                                        :defs (:defs recs) :recognizers recs})
                                          [:app 'f x]))]
    (testing "a Nat"
      (is (= [:lit 1] (rw 'Nat '{k Nat} 'k)))
      (is (= [:lit 1] (rw 'Nat {} [:lit 3])))
      (is (not= [:lit 1] (rw 'Nat '{k Int} 'k)))
      (is (not= [:lit 1] (rw 'Nat {} [:lit -1]))))
    (testing "a Tree"
      (is (= [:lit 1] (rw 'Tree '{t Tree} 't)))
      (is (not= [:lit 1] (rw 'Tree {} 'u)) "an unknown value is not known to be a Tree")
      (is (= [:lit 1] (rw 'Tree '{n Nat} (t/seq-term [[:lit :Node] (t/seq-term [[:lit :Leaf]]) 'n (t/seq-term [[:lit :Leaf]])]))))
      (is (not= [:lit 1] (rw 'Tree {} (t/seq-term [[:lit :Node] (t/seq-term [[:lit :Leaf]]) [:lit -1] (t/seq-term [[:lit :Leaf]])])))))
    (testing "a type with no recognizer takes only a variable of it"
      (is (= [:lit 1] (rw '(Set Int) '{s (Set Int)} 's)))
      (is (not= [:lit 1] (rw '(Set Int) {} [:call 'hash-set [:lit 1]]))))))

(deftest a-fns-contract-is-proved-from-its-code
  (require 'writ.spec-demo.tree)
  (let [[defs] (prover/definitions [['writ.spec-demo.tree
                                     (writ.book/read-forms (clojure.java.io/resource "writ/spec_demo/tree.clj"))]])
        rules (:rules (prover/prove-contracts {:defs defs :tenv tree-tenv
                                                :sigs '{writ.spec-demo.tree/insert {:params [Nat Tree] :ret Tree}
                                                        writ.spec-demo.tree/to-list {:params [Tree] :ret (List Nat)}
                                                        writ.spec-demo.tree/size {:params [Tree] :ret Nat}}}))]
    (is (= '#{insert%contract to-list%contract size%contract size%nonneg%contract}
           (set (map :name rules))))))

(deftest nat-and-int-contracts-are-proved-from-the-code
  (let [forms '[(ns c.nums)
                (defn twice [n] (* 2 n))
                (defn down [n] (- n 1))
                (defn total [xs] (if (seq xs) (+ (first xs) (total (rest xs))) 0))
                (defn half-str [s] (str s))]
        [defs] (prover/definitions [['c.nums forms]])
        rules (:rules (prover/prove-contracts {:defs defs :tenv {}
                                                :sigs '{c.nums/twice {:params [Int] :ret Int}
                                                        c.nums/down {:params [Nat] :ret Nat}
                                                        c.nums/total {:params [(List Nat)] :ret Nat}
                                                        c.nums/half-str {:params [Int] :ret Int}}}))
        names (set (map :name rules))]
    (testing "an Int return is an integer"
      (is (contains? names 'twice%contract)))
    (testing "a Nat return is an integer and not negative"
      (is (contains? names 'total%contract))
      (is (contains? names 'total%nonneg%contract)))
    (testing "a Nat return that can go negative is only an integer"
      (is (contains? names 'down%contract))
      (is (not (contains? names 'down%nonneg%contract))))
    (testing "a signature the code does not keep proves nothing"
      (is (not (contains? names 'half-str%contract))))
    (testing "a proved contract makes a call an integer term, and a Nat"
      (let [ctx (rw/context {:types '{k Nat xs (List Nat)} :lemmas rules})]
        (is (rw/int-term? ctx [:app 'c.nums/twice 'k]))
        (is (= [:lit true] (rw/normalize ctx [:call '<= [:lit 0] [:app 'c.nums/total 'xs]])))
        (is (not= [:lit true] (rw/normalize ctx [:call '<= [:lit 0] [:app 'c.nums/down 'k]])))))))

;; --- rewriting under names, facts and floats --------------------------------------

(deftest fns-that-differ-only-in-parameter-names-are-one-term
  (is (= (norm [:fn '[a] [:call 'inc 'a]]) (norm [:fn '[b] [:call 'inc 'b]])))
  (testing "an inner fn's parameters never capture an outer one's"
    (let [x (norm [:fn '[a] [:fn '[b] [:call '+ 'a 'b]]])]
      (is (= 7 (((t/evaluate x) 3) 4)))))
  (testing "a fact about one is a fact about the other"
    (let [f (fn [p] [:call 'every? [:fn [p] [:call 'odd? p]] 'xs])
          ctx (rw/assume (rw/context {:types '{xs (List Nat)}}) (rw/normalize (rw/context {}) (f 'a)) true)]
      (is (= [:lit true] (rw/normalize ctx (f 'b)))))))

(deftest what-picks-parts-of-integers-holds-no-float
  (let [ctx {:types '{xs (List Nat) ys (List Double)}}
        pick (fn [v] [:call 'filter [:fn '[y] [:call 'odd? 'y]] v])]
    (is (= [:lit true] (norm ctx [:call '= (pick 'xs) (pick 'xs)])))
    (is (= [:lit true] (norm ctx [:call '= (pick 'ys) (pick 'ys)])) "a law's Doubles hold no NaN")
    (let [sq [:call 'map [:fn '[y] [:call '* 'y 'y]] 'ys]]
      (is (= '= (second (norm ctx [:call '= sq sq]))) "a product of them may be one"))
    (testing "and a fold that only arranges them"
      (let [fold [:call 'reduce [:fn '[s x] [:call 'cons 'x 's]] [:sq [:enil]] 'xs]]
        (is (= [:lit true] (norm ctx [:call '= fold fold])))))
    (testing "a shared first part leaves the rest to compare"
      (let [ctx {:types '{a {:writ/elems Nat} b Nat c Nat}}]
        (is (= (norm ctx [:call '= 'b 'c])
               (norm ctx [:call '= [:sq [:eapp 'a [:econs 'b [:enil]]]] [:sq [:eapp 'a [:econs 'c [:enil]]]]])))))))

(deftest a-lemma-binds-a-free-variable-from-the-facts
  ;; (every? #(> % ?v) ?B) and ?x <= ?v: nothing in ?B is below ?x.  The
  ;; left side binds ?x and ?B; ?v comes from a fact.
  (let [above (fn [v b] [:call 'every? [:fn '[y] [:call '> 'y v]] b])
        below (fn [x b] [:call 'filter [:fn '[y] [:call '< 'y x]] b])
        types '{x Nat v Nat xs (List Nat) ?x Nat ?v Nat ?B (List Nat)}
        n0 (rw/context {:types types})
        rule {:name 'none-below :vars '#{?x ?v ?B}
              :hyp (rw/normalize n0 [:if (above '?v '?B) [:call '<= '?x '?v] [:lit false]])
              :lhs (rw/normalize n0 (below '?x '?B)) :rhs [:sq [:enil]]}
        ctx (fn [facts] (reduce (fn [c f] (rw/assume c (rw/normalize n0 f) true))
                                (rw/context {:types types :lemmas [rule]}) facts))]
    (is (= [:sq [:enil]] (rw/normalize (ctx [(above 'v 'xs) [:call '<= 'x 'v]]) (below 'x 'xs))))
    (testing "without the fact, or with the wrong bound, it stays"
      (is (not= [:sq [:enil]] (rw/normalize (ctx [[:call '<= 'x 'v]]) (below 'x 'xs))))
      (is (not= [:sq [:enil]] (rw/normalize (ctx [(above 'v 'xs) [:call '< 'v 'x]]) (below 'x 'xs)))))))

(deftest a-rewrite-to-itself-is-not-applied
  ;; an induction hypothesis at the empty list can read () -> (): applying
  ;; it would read its hypothesis, which holds (), again and again
  (let [ih {:lhs [:sq [:enil]] :rhs [:sq [:enil]]
            :hyp [:call 'every? [:fn '[y] [:call 'odd? 'y]] [:sq [:enil]]]}]
    (is (= [:sq [:enil]] (rw/normalize (rw/context {:ih [ih] :fuel 200}) [:call 'rest [:nil]])))))

(deftest a-rule-whose-hypothesis-holds-its-own-left-side-is-read-once
  (let [odds (fn [v] [:call 'every? [:fn '[y] [:call 'odd? 'y]] v])
        back [:call 'reverse 'xs]
        norm (fn [opts x] (rw/normalize (rw/context (merge {:types '{xs (List Int)} :fuel 200} opts)) x))]
    (testing "() of a known kind, and () of none"
      (is (= [:sq [:enil] :seq]
             (norm {:ih [{:lhs [:sq [:enil]] :rhs [:sq [:enil] :seq] :hyp (odds [:sq [:enil]])}]} [:call 'rest [:nil]]))))
    (testing "a hypothesis or a lemma that holds only of an xs it is not shown for stays unused"
      (is (= back (norm {:ih [{:lhs back :rhs 'xs :hyp (odds back)}]} back)))
      (is (= back (norm {:lemmas [{:name 'l :vars #{} :lhs back :rhs [:sq [:enil]] :hyp (odds back)}]} back))))
    (testing "and one that does is used"
      (let [fact {(rw/normalize (rw/context {}) (odds back)) true}]
        (is (= 'xs (norm {:facts fact :ih [{:lhs back :rhs 'xs :hyp (odds back)}]} back)))
        (is (= [:sq [:enil]] (norm {:facts fact :lemmas [{:name 'l :vars #{} :lhs back :rhs [:sq [:enil]] :hyp (odds back)}]} back)))))))

;; --- constants and more of clojure.core ------------------------------------------

(deftest named-constants-and-core-fns-are-proved
  (let [r (spec/check 'writ.spec-demo.court-spec {:seed 42})]
    (is (:ok r) (:message r))
    (doseq [l '[a-paddle-stays-on-the-court up-moves-two-rows-away-from-the-wall
                a-tick-moves-at-most-two-rows up-and-down-part-ways
                every-key-keeps-the-paddle-on some-key-moves-it-up
                safe-means-get-head-or-put distance-is-the-gap]]
      (is (= :proved (:status (law-result r l))) (str l ": " (pr-str (law-result r l)))))
    (testing "a law over two Ints rejects a constant distance: each variable gets its own samples"
      (is (= [] (:gaps r))))))

(deftest an-open-clamp-is-refuted-not-proved
  (let [r (spec/check 'writ.spec-demo.court-spec {:seed 42 :target 'writ.spec-demo.court-open})]
    (is (= :failed (:status (law-result r 'a-paddle-stays-on-the-court))))
    (is (not-any? :prover-bug (:laws r)))))

(deftest a-constant-is-its-value
  (require 'writ.spec-demo.court)
  (let [[defs] (prover/definitions [['writ.spec-demo.court
                                     (writ.book/read-forms (clojure.java.io/resource "writ/spec_demo/court.clj"))]])]
    (doseq [[y k] [[-5 [:Up]] [0 [:Down]] [40 [:Down]] [37 [:Idle]] [100 [:Up]]]]
      (is (= ((resolve 'writ.spec-demo.court/move) y k)
             (t/evaluate (:body (get defs 'writ.spec-demo.court/move)) {'y y 'key k}))))
    (is (= true (t/evaluate (:body (get defs 'writ.spec-demo.court/safe?)) {'method :head})))
    (is (= false (t/evaluate (:body (get defs 'writ.spec-demo.court/safe?)) {'method :post})))))

(deftest literal-arithmetic-is-computed
  (is (= [:lit 4] (norm [:call 'quot [:lit 9] [:lit 2]])))
  (is (= [:lit 2] (norm [:call 'mod [:lit -3] [:lit 5]])))
  (is (= [:lit -3] (norm [:call 'rem [:lit -3] [:lit 5]])))
  (testing "a division by zero is left alone, not folded"
    (is (= [:call 'quot [:lit 1] [:lit 0]] (norm [:call 'quot [:lit 1] [:lit 0]])))))

(deftest division-by-a-literal-is-bounded
  (let [ctx (rw/context {:types {'n 'Int}})
        holds? (fn [x] (= [:lit true] (rw/normalize ctx x)))]
    (testing "mod by a positive k is 0 to k-1, by a negative k is k+1 to 0"
      (is (holds? [:call '<= [:lit 0] [:call 'mod 'n [:lit 7]]]))
      (is (holds? [:call '<= [:call 'mod 'n [:lit 7]] [:lit 6]]))
      (is (holds? [:call '<= [:call 'mod 'n [:lit -7]] [:lit 0]]))
      (is (holds? [:call '<= [:lit -6] [:call 'mod 'n [:lit -7]]])))
    (testing "quot by k is within |k|-1 of n/k, rem within |k|-1 of 0"
      (is (holds? [:call '<= [:call '* [:lit 7] [:call 'quot 'n [:lit 7]]] [:call '+ 'n [:lit 6]]]))
      (is (holds? [:call '<= [:call '- 'n [:lit 6]] [:call '* [:lit 7] [:call 'quot 'n [:lit 7]]]]))
      (is (holds? [:call '<= [:call 'rem 'n [:lit 7]] [:lit 6]])))
    (testing "nothing more: mod is not always 0"
      (is (not (holds? [:call '= [:call 'mod 'n [:lit 7]] [:lit 0]]))))
    (testing "an untyped operand is not an integer"
      (is (not (holds? [:call '<= [:lit 0] [:call 'mod 'x [:lit 7]]]))))))

(deftest division-bounds-agree-with-the-runtime
  (doseq [n (range -40 41), k (remove zero? (range -9 10))]
    (let [j (dec (abs k))]
      (is (if (pos? k) (<= 0 (mod n k) j) (<= (- j) (mod n k) 0)) [n k])
      (is (<= (- j) (rem n k) j) [n k])
      (is (<= (- j) (- n (* k (quot n k))) j) [n k]))))

(deftest terms-sort-in-the-order-they-print
  (let [xs ['b [:lit 2] 'a [:lit 10] [:call 'f 'x] "s" :k]]
    (is (= (sort-by pr-str xs) (t/sort-printed xs)))
    (is (= (sort-by (comp pr-str key) {'b 1 'a 2 [:lit 1] 3})
           (t/sort-printed key {'b 1 'a 2 [:lit 1] 3})))))

(deftest a-summary-reads-a-shared-trace-once
  (let [split {:by :split :on [:le [:lin 0 [['x 1]]]] :proofs []}
        shared {:by :cases :proofs [split split]}
        trace {:by :symbolic :proofs [shared shared {:by :solver} {:by :list-cases :on 'xs}]}]
    (is (= "by symbolic evaluation, splitting on (<= 0 x), with the solver, with cases on xs"
           (prover/summary trace)))))

;; --- loops whose index climbs to a bound -----------------------------------

(defn- index-defs []
  (first (prover/definitions [['writ.spec-demo.index
                               (writ.book/read-forms (clojure.java.io/resource "writ/spec_demo/index.clj"))]])))

(deftest a-loop-takes-only-the-locals-it-reads
  ;; scan's loop never reads start, so a call of it does not name start:
  ;; the hypothesis at start + 1 then matches the loop's own next step
  (let [defs (index-defs)
        body (:body (get defs 'writ.spec-demo.index/scan))]
    (is (= 4 (count (:params (get defs (second body))))))
    (is (not (contains? (set (drop 3 body)) 'start)))))

(deftest a-recursion-on-integer-guards-unfolds-one-level-at-a-time
  (let [ctx (rw/context {:defs (index-defs) :fuel 300 :types '{xs (Vec Any) k Any i Nat}})
        n (rw/normalize ctx '[:app writ.spec-demo.index/tally xs k i])]
    (is (= 2 (count (filter #(= [:app 'writ.spec-demo.index/tally 'xs 'k [:lin 1 [['i 1]]]] %)
                            (t/subterms n)))))))

(deftest loops-climbing-to-a-bound-are-proved-by-induction-on-what-is-left
  (let [t0 (System/currentTimeMillis)
        r (spec/check 'writ.spec-demo.index-spec {:seed 3 :cache false})]
    (is (:ok r) (:message r))
    (doseq [l (:laws r) :when (and (not= 'a-tally-counts-from-its-index (:law l)) (not (:totality l)))]
      (is (= :proved (:status l)) (str (:law l) " " (:unproved l)))
      (is (re-find #"induction on \S+ up to \(count xs\)" (str (:proof l))) (str (:law l))))
    (is (< (- (System/currentTimeMillis) t0) 60000))))

(deftest the-checker-rejects-a-bound-that-climbs-with-the-index
  (let [opts {:defs (index-defs) :tenv {} :types '{xs (Vec Any) k Any i Nat}}
        g {:hyps [] :goals '[[:call integer? [:app writ.spec-demo.index/tally xs k i]]]}
        trace {:by :induction :on 'i :ty 'Nat :climb '[:lin 1 [[i 1]]]
               :cases [{:case "" :proof [{:by :rewriting}]} {:case "" :proof [{:by :rewriting}]}]}]
    (is (re-find #"mentions `i`" (str (:reason (writ.prove.check/check-proof opts g trace)))))
    (is (re-find #"not an integer"
                 (str (:reason (writ.prove.check/check-proof opts g (assoc trace :climb 'k))))))))

;; --- seqs of any length ---------------------------------------------------

(defn- lowered [locals form]
  (writ.prove.translate/lower-term (writ.prove.translate/context {}) locals form))

(deftest a-for-is-the-map-and-filter-it-means
  (let [ctx {:types '{xs (List Int)}}]
    (is (= (norm ctx (lowered '[xs] '(map (fn [x] (inc x)) (filter (fn [x] (pos? x)) xs))))
           (norm ctx (lowered '[xs] '(for [x xs :when (pos? x)] (inc x))))))))

(deftest conj-onto-a-vector-adds-at-the-end
  (let [ctx {:types '{xs (List Int)}}]
    (is (= [:lit true] (norm ctx (lowered '[xs] '(= (conj (vec xs) 1) (concat xs [1]))))))
    (testing "onto a value not known to be a vector, conj is a call the rewriter does not
              read as adding at the end (onto a list it adds at the front)"
      (is (= [:call 'conj 'xs [:lit 1]] (lowered '[xs] '(conj xs 1))))
      (is (not= [:lit true] (norm ctx (lowered '[xs] '(= (conj xs 1) (concat xs [1])))))))))

(deftest a-seq-is-sequential
  (is (= [:lit true] (norm [:call 'sequential? [:sq [:econs [:lit 1] t/enil]]])))
  (is (= [:lit false] (norm [:call 'sequential? t/tnil]))))

(deftest a-fact-about-a-name-is-not-about-a-parameter-of-that-name
  ;; a fact that happens to name a fn literal's canonical parameter says
  ;; nothing about the values the fn is called with
  (let [p (symbol "%1_0")
        ctx (rw/assume (rw/context {:types '{cs (List Any)}}) [:call '= [:call 'first p] [:lit 99]] true)
        n (rw/normalize ctx [:call 'some [:fn [p] [:call '= [:call 'first p] [:lit 99]]] 'cs])]
    (is (not= [:lit true] n))
    (is (not (some #{[:fn [p] [:lit true]]} (t/subterms n))))))

;; --- NaN -------------------------------------------------------------------------

(deftest same-is-equality-with-nan-the-same-as-nan
  (is (t/same ##NaN ##NaN))
  (is (t/same [1 [##NaN]] '(1 (##NaN))))
  (is (t/same {:a ##NaN} {:a ##NaN}))
  (is (not (t/same 1 1.0)))
  (is (not (t/same [##NaN] [##NaN 1]))))

(deftest a-value-that-may-be-nan-is-the-same-as-itself-but-not-equal
  (let [ctx {:types '{x Any! y Any}}]
    (is (= [:lit true] (norm ctx [:call 'writ.prove.term/same 'x 'x])))
    (is (= [:call '= 'x 'x] (norm ctx [:call '= 'x 'x])) "an Any! may be NaN, which = says is not itself")
    (is (= [:lit true] (norm ctx [:call '= 'y 'y])) "an Any holds no NaN")
    (is (= [:lit true] (norm ctx [:call 'writ.prove.term/same [:sq [:econs [:lit :v] [:econs 'x t/enil]]]
                                  [:sq [:econs [:lit :v] [:econs 'x t/enil]]]])))
    (is (= [:lit true] (norm [:call 'writ.prove.term/same [:lit ##NaN] [:lit ##NaN]])))
    (is (= [:lit false] (norm [:call '= [:lit ##NaN] [:lit ##NaN]])))))

(deftest the-rules-hold-with-nan-among-the-values
  ;; the self-test's values take in NaN: max and min on a NaN are NaN, so
  ;; they are comparisons only on integers
  (is (:ok (rw/self-test)))
  (is (:ok (rw/ground-check 600 7))))

(deftest nothing-is-equal-to-a-nan-and-an-integer-is-a-number
  (is (= [:lit false] (norm {:types '{v Any!}} [:call '= 'v [:lit ##NaN]])))
  (is (= [:lit false] (norm [:call '= [:lit ##NaN] [:lit ##NaN]])))
  (is (= [:lit true] (norm {:types '{n Int}} [:call 'number? 'n])))
  (is (= [:lit false] (norm [:call 'number? [:sq [:econs [:lit 1] t/enil]]]))))

(deftest a-fn-value-is-a-fn-and-data-is-not
  (is (= [:lit true] (norm [:call 'fn? [:cfn 'inc]])))
  (is (= [:lit true] (norm [:call 'fn? [:fn '[x] 'x]])))
  (is (= [:lit false] (norm [:call 'fn? [:lit :k]])))
  (is (= [:lit false] (norm [:call 'fn? [:sq t/enil]])))
  (is (= [:lit false] (norm [:call 'fn? [:call 'hash-map [:lit :a] [:lit 1]]]))))

(deftest equality-is-one-term-whichever-way-round
  (is (= (norm {:types '{m Int n Int}} [:call '= 'm 'n])
         (norm {:types '{m Int n Int}} [:call '= 'n 'm])))
  (is (= (norm {:types '{m Keyword n Keyword}} [:call 'not [:call '= 'm 'n]])
         (norm {:types '{m Keyword n Keyword}} [:call 'not [:call '= 'n 'm]]))))

(deftest keep-of-a-when-is-a-map-over-a-filter
  (let [p [:call 'pos? 'x]
        v [:call 'vector 'x]]
    (is (= (norm {:types '{xs (Vec Int)}} [:call 'map [:fn '[x] v] [:call 'filter [:fn '[x] p] 'xs]])
           (norm {:types '{xs (Vec Int)}} [:call 'keep [:fn '[x] [:if p v t/tnil]] 'xs])))
    (is (= (norm {:types '{xs (Vec Int)}} [:call 'map [:fn '[x] v] [:call 'filter [:fn '[x] [:call 'not p]] 'xs]])
           (norm {:types '{xs (Vec Int)}} [:call 'keep [:fn '[x] [:if p t/tnil v]] 'xs])))
    (testing "a kept value that may be nil is left alone"
      (is (= 'keep (second (norm {:types '{xs (Vec Int)}} [:call 'keep [:fn '[x] [:if p [:call 'get 'm 'x] t/tnil]] 'xs])))))))

(deftest no-false-law-about-seqs-is-proved
  (testing "a test of seq? that is no map destructure is read as written"
    (is (not (:proved (prover/prove-law (:law (law-input 'writ.spec-demo.seqy-spec 'head-and-second-agree-on-nil)))))))
  (testing "an nth of a list that may be nil may be nil"
    (is (not (:proved (prover/prove-law (:law (law-input 'writ.spec-demo.seqy-spec 'always-picks-one))))))))

(deftest a-binding-runs-though-its-value-is-not-used
  (let [target 'writ.spec-demo.unused
        [defs own] (prover/definitions [[target (writ.book/read-forms (#'writ.spec.surface/source-url target))]])
        law {:prop '(forall [v (Vec Nat)] (= 0 (writ.spec-demo.unused/pick v)))
             :defs defs :own own :target target :tenv {}
             :rets {'writ.spec-demo.unused/pick 'Nat}}]
    (is (:proved (prover/prove-law law)) "what it returns does not depend on the binding")
    (is (not (:proved (prover/prove-law (assoc law :total true))))
        "but it throws on a short vector, so it is not proved never to throw")))

(deftest a-vector-mapped-by-place-is-read-symbolically
  (let [target 'writ.spec-demo.numbered
        [defs own] (prover/definitions [[target (writ.book/read-forms (#'writ.spec.surface/source-url target))]])
        prove #(prover/prove-law {:prop (list 'forall '[xs (Vec Nat)] (list 'forall '[i Nat] %))
                                  :defs defs :own own :target target :tenv {}
                                  :rets {'writ.spec-demo.numbered/number-items '(Vec {:i Nat :x Nat})}
                                  :prover {:order [:symbolic]}})]
    (is (:proved (prove '(=> (< i (count xs)) (= i (:i (nth (writ.spec-demo.numbered/number-items xs) i)))))))
    (is (:proved (prove '(=> (< i (count xs)) (= (nth xs i) (:x (nth (writ.spec-demo.numbered/number-items xs) i)))))))
    (is (not (:proved (prove '(=> (< i (count xs)) (= (inc i) (:i (nth (writ.spec-demo.numbered/number-items xs) i))))))))))

(deftest a-binding-read-on-every-path-is-not-marked
  ;; (strict init body) keeps a binding that may go unread; one the body
  ;; reads first -- a case's scrutinee, an element of a literal -- runs there
  (let [strict? #(boolean (some #{'writ.prove.term/strict} (flatten (lowered '[a] %))))]
    (is (not (strict? '(let [x (inc a)] (case x 1 :one :other)))))
    (is (not (strict? '(let [x (inc a)] [x 1]))))
    (is (not (strict? '(let [x (inc a)] {:k x}))))
    (is (strict? '(let [x (inc a)] (if (pos? a) x 0)))
        "read on one branch only, it is kept")))

(deftest a-search-out-of-steps-stops-at-the-same-place
  ;; a law's search is bounded by steps, not time: with too few it stops,
  ;; and two runs of it take the same steps
  (let [target 'writ.spec-demo.numbered
        [defs own] (prover/definitions [[target (writ.book/read-forms (#'writ.spec.surface/source-url target))]])
        law {:prop '(forall [xs (Vec Nat)] (forall [i Nat] (=> (< i (count xs)) (= i (:i (nth (writ.spec-demo.numbered/number-items xs) i))))))
             :defs defs :own own :target target :tenv {}
             :rets {'writ.spec-demo.numbered/number-items '(Vec {:i Nat :x Nat})}}
        short (prover/prove-law (assoc law :prover {:law-steps 50}))]
    (is (:proved (prover/prove-law law)))
    (is (not (:proved short)))
    (is (= "the search ran out of steps" (:reason short)))
    (is (= (map :steps (:attempts (prover/prove-law law)))
           (map :steps (:attempts (prover/prove-law law)))))))
