(ns writ.kernel.mvar-test
  "Metavariables exist for the meta layer only: the kernel refuses any
  declaration that holds one, an expression or a universe metavariable,
  in a type, a value or an inductive block (Lean's
  check_no_metavar_no_fvar)."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.kernel.env :as env]
            [writ.kernel.expr :as e]
            [writ.kernel.inductive :as ind]
            [writ.kernel.level :as l]
            [writ.kernel.name :as n]
            [writ.kernel.tc :as tc]))

(defn- nm [s] (n/from-string s))
(def ^:private type0 (e/sort (l/succ l/zero)))

(defn- refusal [f]
  (try (f) nil (catch clojure.lang.ExceptionInfo ex (:kernel/error (ex-data ex)))))

(deftest flags
  (let [m (e/mvar 3)]
    (is (e/mvar? m))
    (is (= 3 (e/mvar-id m)))
    (is (e/has-mvar? m))
    (is (e/has-expr-mvar? m))
    (is (e/has-mvar? (e/app (e/const (nm "f") []) m)))
    (is (e/has-mvar? (e/pi "x" type0 (e/lam "y" m (e/bvar 0) :default) :default)))
    (is (not (e/has-mvar? (e/pi "x" type0 (e/bvar 0) :default)))))
  (testing "a universe metavariable sets has-mvar but not has-expr-mvar"
    (let [s (e/sort (l/mvar 1))]
      (is (e/has-mvar? s))
      (is (not (e/has-expr-mvar? s)))
      (is (e/has-mvar? (e/const (nm "List") [(l/mvar 1)])))
      (is (l/has-mvar? (l/max (l/param (nm "u")) (l/succ (l/mvar 1)))))))
  (testing "equality and hashing see the id"
    (is (= (e/mvar 5) (e/mvar 5)))
    (is (not= (e/mvar 5) (e/mvar 6)))
    (is (= (l/mvar 2) (l/mvar 2)))
    (is (not= (l/mvar 2) (l/mvar 3)))))

(def ^:private base
  (-> env/empty-env
      (tc/add-decl {:kind :axiom :name (nm "A") :level-params [] :type type0})
      (tc/add-decl {:kind :axiom :name (nm "a") :level-params [] :type (e/const (nm "A") [])})))

(deftest declarations-holding-metavariables-are-refused
  (testing "an expression metavariable in a type"
    (is (= :has-mvar (refusal #(tc/add-decl base {:kind :axiom :name (nm "x") :level-params [] :type (e/mvar 0)})))))
  (testing "in a theorem's or definition's value"
    (is (= :has-mvar (refusal #(tc/add-decl base {:kind :def :name (nm "d") :level-params []
                                                   :type (e/const (nm "A") []) :value (e/mvar 0)
                                                   :hints :abbrev :safety :safe :all [(nm "d")]}))))
    (is (= :has-mvar (refusal #(tc/add-decl base {:kind :opaque :name (nm "o") :level-params []
                                                   :type (e/const (nm "A") [])
                                                   :value (e/app (e/lam "x" (e/const (nm "A") []) (e/bvar 0) :default)
                                                                 (e/mvar 1))
                                                   :all [(nm "o")]})))))
  (testing "a universe metavariable"
    (is (= :has-mvar (refusal #(tc/add-decl base {:kind :axiom :name (nm "y") :level-params []
                                                   :type (e/sort (l/mvar 0))}))))
    (is (= :has-mvar (refusal #(tc/add-decl base {:kind :def :name (nm "d") :level-params []
                                                   :type (e/sort (l/succ l/zero))
                                                   :value (e/sort (l/mvar 0))
                                                   :hints :abbrev :safety :safe :all [(nm "d")]})))))
  (testing "in an inductive block"
    (is (= :has-mvar (refusal #(ind/add-declaration base {:lparams [] :nparams 0 :unsafe? false
                                                          :types [{:name (nm "T") :type (e/sort (l/mvar 0)) :ctors []}]}))))
    (is (= :has-mvar (refusal #(ind/add-declaration
                                base {:lparams [] :nparams 0 :unsafe? false
                                      :types [{:name (nm "T") :type type0
                                               :ctors [{:name (nm "T.mk")
                                                        :type (e/pi "x" (e/mvar 0) (e/const (nm "T") []) :default)}]}]})))))
  (testing "the same declarations without the metavariable are admitted"
    (is (some? (tc/add-decl base {:kind :def :name (nm "d") :level-params [] :type (e/const (nm "A") [])
                                  :value (e/const (nm "a") []) :hints :abbrev :safety :safe :all [(nm "d")]})))))
