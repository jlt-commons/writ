(ns writ.lean.clj-model-records-test
  "Records and closed multimethods in the kernel route. A defrecord's value
  is a record of its class in the model (`vrec`), equal to a record of its
  class with the same entries and to nothing else, as on Jolt; a closed
  multimethod is the one fn writ.multi reads it as, while its methods are
  all in its namespace's source."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.callees :as callees]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model-support :as s]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.spec :as spec]
            [writ.spec.fit :as fit]
            [writ.spec.surface :as surface]
            [writ.spec-demo.points-open-spec]
            [writ.spec-demo.figures]
            [writ.spec-demo.kernel-multi]
            [writ.spec-demo.points :as pts]))

(use-fixtures :once core-support/isolated-session)

(def ^:private P 'writ.spec-demo.points)
(defn- p [s] (symbol (str P) (str s)))

(defn- check [spec-ns law prop]
  (kl/ensure-session!)
  (kl/check-law spec-ns law prop {} {:budget-ms 600000}))

(defn- model
  "The model's answer for `(src args…)`, src read in the points namespace: {:some v} or nil."
  [k src & args]
  (kl/ensure-session!)
  (binding [callees/*find-source* kl/find-source callees/*find-constant* kl/find-constant
            a/*verbose* false]
    (kl/forget-sources!)
    (s/define-model! k src P)
    (m/evaluate (list* (symbol k) (map m/encode args)))))

(deftest a-record-is-modelled-as-a-record-of-its-class
  (testing "the constructors build what Jolt builds, decoded back to the record"
    (is (= {:some (pts/->Point 1 2)} (model "rec.ctor" (list 'fn '[x y] (list (p '->Point) 'x 'y)) 1 2)))
    (doseq [arg [{:x 1 :y 2} {:z 1 :x 2 :w 3} nil (pts/->Point 5 6)]]
      (let [r (model (str "rec.from" (hash arg)) (list 'fn '[m] (list (p 'map->Point) 'm)) arg)]
        (is (= {:some (pts/map->Point arg)} r) (pr-str arg))
        (is (= (seq (pts/map->Point arg)) (seq (:some r))) (str "entry order of " (pr-str arg))))))
  (testing "assoc keeps the class; reading a record reads its entries"
    (is (= {:some (assoc (pts/->Point 1 2) :x 9)}
           (model "rec.assoc" (list 'fn '[r] '(assoc r :x 9)) (pts/->Point 1 2))))
    (is (= {:some 2} (model "rec.count" '(fn [r] (count r)) (pts/->Point 1 2))))
    (is (= {:some true} (model "rec.has" '(fn [r] (contains? r :y)) (pts/->Point 1 2))))
    (is (= {:some [true true]} (model "rec.preds" '(fn [r] [(map? r) (record? r)]) (pts/->Point 1 2)))))
  (testing "where a record and a map part ways the model makes no claim"
    (doseq [[k src] [["rec.dissoc" '(fn [r] (dissoc r :x))] ["rec.empty" '(fn [r] (empty r))]
                     ["rec.call" '(fn [r] (r :x))]]]
      (is (nil? (model k src (pts/->Point 1 2))) k))))

(deftest a-record-is-not-equal-to-a-map-with-its-entries
  (doseq [prop [(list 'forall '[x Int y Int] (list '= (list (p '->Point) 'x 'y) '{:x x :y y}))
                (list 'forall '[x Int y Int] (list '= '{:x x :y y} (list (p 'map->Point) '{:x x :y y})))
                (list 'forall '[x Int] (list 'record? '{:x x}))
                (list 'forall '[x Int y Int] (list '= (list (p '->Point) 'x 'y) (list (p '->Point) 'y 'x)))]]
    (is (= :not-checked (:kernel (check P 'false-law prop))) (pr-str prop)))
  (testing "what does hold of records is checked"
    (doseq [prop [(list 'forall '[x Int y Int] (list 'not= (list (p '->Point) 'x 'y) '{:x x :y y}))
                  (list 'forall '[x Int y Int] (list '= 'x (list :x (list (p 'map->Point) '{:x x :y y}))))
                  (list 'forall '[x Int y Int] (list 'record? (list (p '->Point) 'x 'y)))
                  (list 'forall '[x Int y Int] (list 'writ.spec/record-of? (list (p '->Point) 'x 'y) "Point"))]]
      (is (= :checked (:kernel (check P 'law prop))) (pr-str prop)))))

(deftest a-records-spec-is-taken-to-the-kernel
  ;; a Point is any Point record, its fields and any other entries (a record type is open:
  ;; (assoc p :z 1) is a Point); a law that reads and changes its fields holds whatever the
  ;; others are, and is checked (map->R of an open map, writ.lean.clj-model.open)
  (let [r (spec/check 'writ.spec-demo.points-spec {:seed 42 :adequacy false :kernel {:budget-ms 600000}})
        k (into {} (for [l (:laws r)] [(:law l) (get-in l [:kernel :status])]))]
    (doseq [l '[shift-moves-x shift-keeps-y mirror-twice-is-the-point mirror-swaps moving:point:mirror moving:point:shift]]
      (is (= :kernel-checked (k l)) (str l))))
  (testing "one true of a Point's fields alone is not: mirror drops the other entries"
    (let [s 'writ.spec-demo.points-open-spec
          r (kl/check-law s 'mirror-twice-is-the-point
                          (list 'forall '[q Point] (list '= 'q (list (p 'mirror) (list (p 'mirror) 'q))))
                          (fit/type-env-of (get @surface/registry s) s) {:budget-ms 600000})]
      (is (= :not-checked (:kernel r)) (pr-str r))))
  (testing "an open map made a record: its fields, and its other entries kept"
    (doseq [[law prop ok?] [['from-open (list 'forall '[m {:x Int :y Int}] (list '= '(:x m) (list :x (list (p 'map->Point) 'm)))) true]
                            ['from-open-opt (list 'forall '[m {:x (Opt Int) :y Int}] (list '= '(:x m) (list :x (list (p 'map->Point) 'm)))) true]
                            ['from-open-count (list 'forall '[m {:x Int :y Int}] (list '= 2 (list 'count (list (p 'map->Point) 'm)))) false]
                            ['from-open-z (list 'forall '[m {:x Int :y Int}] (list 'nil? (list :z (list (p 'map->Point) 'm)))) false]]]
      (is (= (if ok? :checked :not-checked) (:kernel (check P law prop))) (str law)))))

(def ^:private M 'writ.spec-demo.kernel-multi)

(deftest a-closed-multimethod-is-its-dispatch
  (is (= :checked (:kernel (check M 'kind (list 'forall '[n Int] (list '= 1 (list (symbol (str M) "kind") [:a 'n])))))))
  (is (= :checked (:kernel (check M 'default (list 'forall '[n Int] (list '= 0 (list (symbol (str M) "kind") [:b 'n])))))))
  (is (= :checked (:kernel (check M 'label
                                  '(forall [w Nat h Nat] (= "shape" (writ.spec-demo.figures/label [:rect w h])))))))
  (testing "a wrong dispatch result is not checked"
    (doseq [prop [(list 'forall '[n Int] (list '= 0 (list (symbol (str M) "kind") [:a 'n])))
                  (list 'forall '[n Int] (list '= 1 (list (symbol (str M) "kind") [:b 'n])))
                  '(forall [w Nat h Nat] (= "square" (writ.spec-demo.figures/label [:rect w h])))]]
      (is (= :not-checked (:kernel (check M 'wrong prop))) (pr-str prop)))))

(deftest a-multimethod-with-a-method-from-elsewhere-is-refused
  (defmethod writ.spec-demo.kernel-multi/opened :b [_] 2)
  (try
    (let [r (check M 'opened (list 'forall '[n Int] (list '= 1 (list (symbol (str M) "opened") [:a 'n]))))]
      (is (= [:not-checked :unsupported-form] [(:kernel r) (:reason r)]) (pr-str r))
      (is (re-find #"dispatch" (str (:detail r)))))
    (finally (remove-method writ.spec-demo.kernel-multi/opened :b))))
