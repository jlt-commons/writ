(ns writ.type-rep-test
  "Tests for writ.type-rep: the unified type-representation table shared by
   writ.spec.gen, writ.spec.prop, writ.spec.interface,
   writ.lean.clj-model.boundary, and writ.lean.clj-model.laws (writ-x9d.8)."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [writ.kind :as kind]
            [writ.lean.clj-model.boundary :as boundary]
            [writ.lean.clj-model.laws :as kl]
            [writ.spec.gen :as wgen]
            [writ.spec.interface :as iface]
            [writ.spec.prop :as prop]
            [writ.type-rep :as type-rep]))

(deftest base-table-covers-kind-base-types
  (is (= kind/base-types (set (keys type-rep/base-types))))
  (doseq [[t entry] type-rep/base-types]
    (testing (str t)
      (is (vector? (:reps entry)))
      (is (seq (:reps entry)))
      (is (some? (:gen entry)))
      (is (fn? (:conformer entry)))
      (is (fn? (:conformer-form entry)))
      (when (:kernel-type entry)
        (is (string? (get-in entry [:codec :enc])))))))

(deftest compound-table-representations-match-generator-weights
  (doseq [[h entry] type-rep/compound-types]
    (testing (str h)
      (is (vector? (:reps entry)))
      (is (seq (:reps entry)))
      (when-let [ws (:rep-weights entry)]
        (is (= (set (:reps entry)) (set (map first ws)))))
      (when-let [rws (:record-rep-weights entry)]
        (is (= (set (:record-reps entry)) (set (map first rws)))))))
  (testing "every non-nil List representation maps to a value-codec tag"
    (doseq [rep (remove #{:nil} (type-rep/representations 'List))]
      (is (keyword? (type-rep/list-rep-tag rep)) (str rep)))))

(deftest base-generators-conform-to-predicates-and-forms
  (is (identical? wgen/->Drawn type-rep/->Drawn))
  (doseq [t (sort-by str kind/base-types)]
    (testing (str t)
      (let [form (type-rep/conformer-form t 'v)
            pred-from-form (eval (list 'fn ['v] form))
            shape (iface/shape-test 'writ.type-rep-test t 'v)
            pred-from-shape (eval (list 'fn ['v] shape))
            samples (gen/sample (wgen/type->gen t {}) 25)]
        (doseq [v samples]
          (is (prop/conforms? t v {}) (str t " prop/conforms? " (pr-str v)))
          (is (boolean (pred-from-form v)) (str t " conformer-form " (pr-str v)))
          (is (boolean (pred-from-shape v)) (str t " shape-test " (pr-str v))))))))

(deftest boundary-and-value-desc-derive-from-type-rep
  (testing "direct scalar codecs match type-rep"
    (doseq [t '[Nat Int Bool String]]
      (is (= (type-rep/direct-codec t) (boundary/codec t)) (str t))
      (is (= (type-rep/codec-of t) (boundary/codec t)) (str t)))
    (is (= (type-rep/codec-of 'Keyword) boundary/keyword-codec))
    (is (= (type-rep/codec-of 'Symbol) boundary/symbol-codec)))
  (testing "scalar value-desc derives from type-rep/scalar-value-desc"
    (doseq [t '[Nat Int Bool String Keyword Symbol Float Double Float! Double! Any Any!]]
      (let [d (type-rep/scalar-value-desc t)]
        (is (= :scalar (first d)) (str t))
        (is (= d (kl/value-desc t {})) (str t))))
    (doseq [t '[Char Unit]]
      (is (nil? (type-rep/scalar-value-desc t)) (str t))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"the type"
                            (kl/value-desc t {}))
          (str t))))
  (testing "compound value-desc derives from compound-types"
    (is (= [:opt (type-rep/scalar-value-desc 'Int)] (kl/value-desc '(Opt Int) {})))
    (is (= [:vec (type-rep/scalar-value-desc 'Nat)] (kl/value-desc '(Vec Nat) {})))
    (is (= [:list (type-rep/scalar-value-desc 'Bool)] (kl/value-desc '(List Bool) {})))
    (is (= [:set (type-rep/scalar-value-desc 'Keyword)] (kl/value-desc '(Set Keyword) {})))
    (is (= [:map (type-rep/scalar-value-desc 'String) (type-rep/scalar-value-desc 'Int)]
           (kl/value-desc '(Map String Int) {})))
    (is (= [:tuple (type-rep/scalar-value-desc 'Nat) (type-rep/scalar-value-desc 'Bool)]
           (kl/value-desc '(Tuple Nat Bool) {})))
    (is (= [:lits [:a :b]] (kl/value-desc '(Or :a :b) {})))))

(deftest laws-cases-and-conform-form-derive-from-type-rep
  (let [small {:writ.spec/refines {'Small {:var 'x :base 'Int :pred '(< -5 x 5)}}}
        tree {'Tree {:ctors {'leaf {:fields []} 'node {:fields ['Tree 'Int 'Tree]}} :params []}
              'Box {:ctors {'box {:fields ['T]}} :params ['T]}}]
    (testing "binder case counts match table representations"
      (with-redefs [boundary/list-rep-codec (fn [rep kty] {:enc (str "mock-" (name rep) "-" kty)})
                    boundary/value-codec (fn [d] {:ty 'MockV :enc (str "mock-" (name (first d)))})
                    boundary/float-codec (fn [] {:enc "CljM.encFloat"})]
        (is (= (count (type-rep/representations 'List))
               (count (kl/cases '(List Nat) {} (atom 0)))))
        (is (= (count (type-rep/representations 'List))
               (count (kl/cases '(List {:a Int}) {} (atom 0)))))
        (is (= (count (type-rep/representations 'Vec))
               (count (kl/cases '(Vec Nat) {} (atom 0)))))
        (is (= (count (type-rep/representations 'Opt))
               (count (kl/cases '(Opt Int) {} (atom 0)))))
        (is (= (count (type-rep/record-opt-reps))
               (count (kl/cases '{:a (Opt Int)} {} (atom 0)))))
        (is (= 1 (count (kl/cases 'Nat {} (atom 0)))))
        (is (= 1 (count (kl/cases 'Keyword {} (atom 0)))))
        (is (= 1 (count (kl/cases 'Double {} (atom 0)))))
        (is (= 1 (count (kl/cases 'Any {} (atom 0)))))))
    (testing "conform-form lifts inner refinements and returns nil when none exist"
      (let [cf @#'kl/conform-form]
        (is (nil? (cf '(Vec Int) 'xs small)))
        (is (nil? (cf '(Map Keyword Int) 'm small)))
        (is (some? (cf '(Vec Small) 'xs small)))
        (is (some? (cf '(List Small) 'xs small)))
        (is (some? (cf '(Set Small) 'xs small)))
        (is (some? (cf '(Opt Small) 'x small)))
        (is (some? (cf '(Map Keyword Small) 'm small)))
        (is (some? (cf '(Tuple Int Small) 'p small)))
        (is (some? (cf '(Index :id {:id Int :v Small}) 'idx small)))
        (is (some? (cf '(Box Small) 'b (merge tree small))))))))

(deftest collection-conformers-and-nested-parameterized-parity
  (testing "List accepts nil while Vec and Set reject nil, matching shape-test"
    (let [list-shape (eval (list 'fn ['v] (iface/shape-test 'writ.type-rep-test '(List Int) 'v)))
          vec-shape  (eval (list 'fn ['v] (iface/shape-test 'writ.type-rep-test '(Vec Int) 'v)))
          set-shape  (eval (list 'fn ['v] (iface/shape-test 'writ.type-rep-test '(Set Int) 'v)))]
      (doseq [v [nil [] '() [1 2] '(1 2) #{1 2} [1 "x"]]]
        (is (= (boolean (prop/conforms? '(List Int) v {})) (boolean (list-shape v))) (pr-str v))
        (is (= (boolean (prop/conforms? '(Vec Int) v {})) (boolean (vec-shape v))) (pr-str v))
        (is (= (boolean (prop/conforms? '(Set Int) v {})) (boolean (set-shape v))) (pr-str v)))
      (is (true? (prop/conforms? '(List Int) nil {})))
      (is (false? (prop/conforms? '(Vec Int) nil {})))
      (is (false? (prop/conforms? '(Set Int) nil {})))))
  (testing "prop/data-decl, prop/subst, value-desc, conform-form, and conforms? agree on nested parameterized records"
    (let [tenv {:writ.spec/refines {'Small {:var 'x :base 'Int
                                            :pred #(< 0 %)
                                            :pred-form '(< 0 x)
                                            :gen (gen/fmap inc gen/nat)}}
                'Wrap {:ctors {'wrap {:fields ['{:inner A :meta {:tag B :opt (Opt A)}}]}}
                       :params ['A 'B]}}
          ty '(Wrap Small Keyword)]
      (is (nil? (prop/data-decl :writ.spec/refines tenv)))
      (let [[d args] (prop/data-decl ty tenv)]
        (is (= [{:inner 'Small :meta {:tag 'Keyword :opt '(Opt Small)}}]
               (:fields (prop/ctor-info d args 'wrap)))))
      (is (= '(List Int) (prop/subst '(List T) {'T 'Int})))
      (is (= {:x {:y 'Nat}} (prop/subst '{:x {:y T}} {'T 'Nat})))
      (is (= [:data "Wrap"
              [["wrap" [[:record [[:inner (type-rep/scalar-value-desc 'Int) false]
                                  [:meta [:record [[:opt (type-rep/scalar-value-desc 'Int) true]
                                                   [:tag (type-rep/scalar-value-desc 'Keyword) false]]] false]]]]]]]
             (kl/value-desc ty tenv)))
      (let [cf (@#'kl/conform-form ty 'v tenv)
            pred (eval (list 'fn ['v] cf))]
        (is (some? cf))
        (doseq [v (gen/sample (wgen/type->gen ty tenv) 15)]
          (is (true? (prop/conforms? ty v tenv)) (pr-str v))
          (is (true? (boolean (pred v))) (pr-str v)))
        (doseq [[v expected?] [[[:wrap {:inner 3 :meta {:tag :ok}}] true]
                               [[:wrap {:inner 3 :meta {:tag :ok :opt nil}}] true]
                               [[:wrap {:inner 3 :meta {:tag :ok :opt 5}}] true]
                               [[:wrap {:inner 0 :meta {:tag :ok}}] false]
                               [[:wrap {:inner 3 :meta {:tag :ok :opt -1}}] false]]]
          (is (= expected? (boolean (prop/conforms? ty v tenv))) (pr-str v))
          (is (= expected? (boolean (pred v))) (pr-str v)))))))

(deftest float-and-double-conformance-floats-only
  (let [finite-cases [[1.0 true]
                      [0.0 true]
                      [-0.0 true]
                      [(float 1.0) true]
                      [1 false]
                      [1N false]
                      [9223372036854775808N false]
                      [1/2 false]
                      [##NaN false]
                      [##Inf false]
                      [##-Inf false]
                      [nil false]
                      ["1.0" false]]
        bang-cases   [[1.0 true]
                      [0.0 true]
                      [-0.0 true]
                      [(float 1.0) true]
                      [##NaN true]
                      [##Inf true]
                      [##-Inf true]
                      [1 false]
                      [1N false]
                      [9223372036854775808N false]
                      [1/2 false]
                      [nil false]
                      ["1.0" false]]]
    (doseq [[types cases] [['[Double Float] finite-cases]
                           ['[Double! Float!] bang-cases]]
            t types]
      (testing (str t)
        (let [pred-from-form (eval (list 'fn ['v] (type-rep/conformer-form t 'v)))
              pred-from-shape (eval (list 'fn ['v] (iface/shape-test 'writ.type-rep-test t 'v)))]
          (doseq [[v expected?] cases]
            (is (= expected? (boolean (prop/conforms? t v {})))
                (str t " conforms? " (pr-str v)))
            (is (= expected? (boolean (pred-from-form v)))
                (str t " conformer-form " (pr-str v)))
            (is (= expected? (boolean (pred-from-shape v)))
                (str t " shape-test " (pr-str v)))))))))
