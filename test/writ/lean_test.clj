(ns writ.lean-test
  "What a spec may leave out: the target's name, a refinement's predicate,
  a binder's type."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.types]))

(defn- law-result [r nm] (first (filter #(= nm (:law %)) (:laws r))))

(deftest the-target-is-the-spec-namespace-without-spec
  (require 'writ.spec-demo.lean-spec)
  (is (= 'writ.spec-demo.lean (:target (get @spec/registry 'writ.spec-demo.lean-spec)))))

(deftest a-spec-namespace-not-named-spec-must-name-its-target
  (is (thrown-with-msg? Exception #"name the namespace it constrains"
        (eval '(do (ns writ.lean-test.unnamed (:require [writ.spec :refer [spec]]))
                   (spec))))))

(deftest a-refinement-with-no-predicate-is-an-alias
  (require 'writ.spec-demo.lean-spec)
  (let [r (first (filter #(= 'Pair (:name %)) (:refines (get @spec/registry 'writ.spec-demo.lean-spec))))]
    (is (= '(Tuple Nat Nat) (:base r)))
    (is (true? (:pred r)))))

(deftest a-binder-takes-the-type-of-the-slot-it-fills
  (let [r (spec/check 'writ.spec-demo.lean-spec {:seed 42 :adequacy false})]
    (is (:ok r) (:message r))
    (doseq [l '[swapping-twice-is-the-pair total-of-scaled total-of-a-repeat]]
      (is (#{:proved :tested} (:status (law-result r l))) (str l)))))

(deftest a-binder-with-no-slot-or-two-must-be-typed
  (testing "passed to no signed fn"
    (is (thrown-with-msg? Exception #"give `n` a type: it is passed to no signed fn of the target"
          (writ.spec.surface/infer-binders '(forall [n xs] (= n (total xs)))
                              '{total {:params [(List Nat)] :ret Nat}}))))
  (testing "passed to slots of two types"
    (is (thrown-with-msg? Exception #"give `x` a type: it fills slots of types \(List Nat\) and Nat"
          (writ.spec.surface/infer-binders '(forall [x] (= (total x) (scale x [])))
                              '{total {:params [(List Nat)] :ret Nat}
                                scale {:params [Nat (List Nat)] :ret (List Nat)}}))))
  (testing "a typed binder is kept, an untyped one filled in"
    (is (= '(forall [k Nat xs (List Nat)] (= (total xs) k))
           (writ.spec.surface/infer-binders '(forall [k Nat xs] (= (total xs) k))
                               '{total {:params [(List Nat)] :ret Nat}})))))

(deftest an-or-type-is-any-of-its-members
  (let [vs (spec/sample '(Or Nat String) {} 60)]
    (is (some nat-int? vs))
    (is (some string? vs))
    (is (every? #(or (nat-int? %) (string? %)) vs)))
  (is (spec/conforms? '(Or Nat Keyword) :a {}))
  (is (not (spec/conforms? '(Or Nat Keyword) "a" {}))))

(deftest a-vector-is-a-list-to-the-static-check
  (is (writ.types/compat? '(List Any) '(Vec Symbol) {}))
  (is (not (writ.types/compat? '(Vec Any) '(List Symbol) {}))))
