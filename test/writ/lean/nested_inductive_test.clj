(ns writ.lean.nested-inductive-test
  "Nested inductive types (the type occurs inside another inductive's
  parameters, as in node : List RoseT -> RoseT).  The kernel turns nesting
  into mutual induction and generates the recursor with the nested
  induction hypothesis, as Lean's add_inductive does.

  Ported from Ansatz's test/ansatz/nested_inductive_test.clj (Apache 2.0).
  See NOTICE."
  (:require [clojure.test :refer [deftest testing is use-fixtures]]
            [writ.lean.env :as env]
            [writ.lean.eqns-support :as s]
            [writ.lean.expr :as e]
            [writ.lean.inductive :as ind]
            [writ.lean.level :as lvl]
            [writ.lean.name :as name]))

(use-fixtures :once s/with-init-session)

(defn- ensure-rose []
  (when-not (env/lookup (s/env) (name/from-string "RoseT"))
    (ind/define-inductive (s/env) "RoseT" '[]
      [['leaf ['n 'Nat] []]
       ['node ['kids '(List RoseT)] []]]
      :in 'Type)))

(deftest nested-inductive-generates-recursor-with-ih
  (ensure-rose)
  (testing "surface accepts the nested rose tree and the kernel generates recursors"
    (let [rec (env/lookup (s/env) (name/from-string "RoseT.rec"))
          rec1 (env/lookup (s/env) (name/from-string "RoseT.rec_1"))]
      (is (some? rec) "RoseT.rec generated")
      (is (some? rec1) "RoseT.rec_1 (auxiliary nested recursor) generated")
      ;; RoseT has leaf, node and the nested List RoseT nil, cons: 4 minors, 2 motives
      (is (= 2 (:num-motives rec)))
      (is (= 4 (:num-minors rec)))
      (is (re-find #"RoseT\.node" (e/->string (env/ci-type rec)))))))

(deftest nested-recursion-computes-through-nesting
  (ensure-rose)
  (testing "a recursive function that folds results over the nested children (leaf count)"
    (let [M (s/env)
          u1 (lvl/succ lvl/zero)
          c (fn [s] (e/const' (name/from-string s) []))
          cL (fn [s ls] (e/const' (name/from-string s) ls))
          RT (c "RoseT") Nat* (c "Nat")
          listRT (e/app (cL "List" [lvl/zero]) RT)
          nadd (fn [a b] (e/app* (c "Nat.add") a b))
          leaf-case (e/lam "n" Nat* (e/lit-nat 1) :default)
          node-case (e/lam "kids" listRT (e/lam "ih" Nat* (e/bvar 0) :default) :default)
          nil-case (e/lit-nat 0)
          cons-case (e/lam "h" RT (e/lam "t" listRT (e/lam "hh" Nat*
                                                           (e/lam "th" Nat* (nadd (e/bvar 1) (e/bvar 0)) :default) :default) :default) :default)
          count (fn [tree] (e/app* (cL "RoseT.rec" [u1])
                                   (e/lam "_" RT Nat* :default) (e/lam "_" listRT Nat* :default)
                                   leaf-case node-case nil-case cons-case tree))
          leaf (fn [n] (e/app (c "RoseT.leaf") (e/lit-nat n)))
          lcons (fn [h t] (e/app* (cL "List.cons" [lvl/zero]) RT h t))
          lnil (e/app (cL "List.nil" [lvl/zero]) RT)
          tree (e/app (c "RoseT.node") (lcons (leaf 1) (lcons (leaf 2) (lcons (leaf 3) lnil))))
          eqNat (fn [a b] (e/app* (cL "Eq" [u1]) Nat* a b))
          refl (fn [a] (e/app* (cL "Eq.refl" [u1]) Nat* a))]
      (is (env/verifies? M (eqNat (count tree) (e/lit-nat 3)) (refl (e/lit-nat 3)))
          "countLeaves(node [leaf1,leaf2,leaf3]) reduces to 3 via the nested recursion")
      (is (not (env/verifies? M (eqNat (count tree) (e/lit-nat 2)) (refl (e/lit-nat 2))))
          "wrong count rejected"))))

(deftest non-positive-nested-still-rejected
  (testing "a negative occurrence inside the nesting is still rejected"
    (is (thrown? Exception
                 (ind/define-inductive (s/env) "BadNest" '[]
                   [['mk ['f '(List (=> BadNest BadNest))] []]]
                   :in 'Type)))))
