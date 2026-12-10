(ns writ.lean.clj-model-lists-test
  "Plain Clojure functions over a list parameter proved by the model's default script with no
   tactics from the user (writ.lean.clj-model.lists): map, filter, a count of a filter, a
   guarded map, a boolean reduce, `(map inc xs)`, a sum, and loops testing each element. Each
   `.conforms` and `.spec` is re-checked by the kernel on its own, rests on no sorry, and the
   model they speak of agrees with the function run on Jolt, past long range too: Jolt's boxed
   `inc` and `+` promote to a BigInt there, and so does the model.

   A function that throws on some input of its declared types does not conform: `(map (fn [x]
   (if (neg? x) (throw …) x)) xs)` fails the script, and the model makes no claim on a list
   holding a negative number."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model-support :as s :refer [lookup]]))

(def ^:private this-ns 'writ.lean.clj-model-lists-test)

(def ^:private lists
  [[[]] [[1 2 3]] [[1 -2 3]] [[0]] [[-1 -5]] [[7 0 7]] [[Long/MAX_VALUE Long/MIN_VALUE]] [[999 1000 1001]]
   [[Long/MAX_VALUE Long/MAX_VALUE]] [[9223372036854775808N -1]]])

(def ^:private cases
  "[f params ret source jolt-fn]"
  [['l-mapv '[xs :- (List Int)] '(List Bool) '(fn [xs] (mapv pos? xs)) (fn [xs] (mapv pos? xs))]
   ['l-filter '[xs :- (List Int)] '(List Int) '(fn [xs] (filter pos? xs)) (fn [xs] (filter pos? xs))]
   ['l-count-filter '[xs :- (List Int)] 'Int '(fn [xs] (count (filter pos? xs))) (fn [xs] (count (filter pos? xs)))]
   ['l-map-inc '[xs :- (List Int)] '(List Int) '(fn [xs] (map inc xs)) (fn [xs] (map inc xs))]
   ['l-sum '[xs :- (List Int)] 'Int '(fn [xs] (reduce + 0 xs)) (fn [xs] (reduce + 0 xs))]
   ['l-map-inc-below '[xs :- (List Int)] '(List Int)
    '(fn [xs] (map (fn [x] (if (< x 1000) (inc x) x)) xs))
    (fn [xs] (map (fn [x] (if (< x 1000) (inc x) x)) xs))]
   ['l-any-neg '[xs :- (List Int)] 'Bool
    '(fn [xs] (reduce (fn [acc x] (or acc (neg? x))) false xs))
    (fn [xs] (reduce (fn [acc x] (or acc (neg? x))) false xs))]
   ['l-loop-pos '[xs :- (List Int)] 'Bool
    '(fn [xs] (loop [s (seq xs)] (cond (nil? s) true (pos? (first s)) false :else (recur (next s)))))
    (fn [xs] (loop [s (seq xs)] (cond (nil? s) true (pos? (first s)) false :else (recur (next s)))))]
   ;; an integer literal's magnitude is part of the loop's fuel (writ.lean.clj-model.translate/default-fuel)
   ['l-loop-seven '[xs :- (List Int)] 'Bool
    '(fn [xs] (loop [s (seq xs)] (cond (nil? s) true (= 7 (first s)) false :else (recur (next s)))))
    (fn [xs] (loop [s (seq xs)] (cond (nil? s) true (= 7 (first s)) false :else (recur (next s)))))]])

(def ^:private not-conforming
  "[f params ret source witness]: no proof, and the model makes no claim on the witness."
  [['l-neg-throws '[xs :- (List Int)] '(List Int) '(fn [xs] (map (fn [x] (if (neg? x) (throw (ex-info "neg" {})) x)) xs))
    [[1 -2]]]])

(use-fixtures :once
  (fn [f] (s/setup (fn []
                     (doseq [[n params ret src] (concat cases not-conforming)]
                       (b/define-modelled! n params ret src this-ns))
                     (f)))))

(defn- rechecked?
  "Does the kernel accept the theorem `n` again, from its statement and proof alone?"
  [n]
  (let [{:keys [type value]} (lookup n)]
    (env/verifies? (a/env) type value)))

(deftest default-script-proves-list-functions
  (doseq [[f _ _ _ jolt-f] cases]
    (testing (str f)
      (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! f []))) "no user tactics")
      (doseq [thm [(str f ".conforms") (str f ".spec")]]
        (is (= :thm (:kind (lookup thm))) thm)
        (is (rechecked? thm) (str thm " kernel-checks on its own"))
        (is (not-any? #{"sorryAx"} (a/collect-axioms thm)) (str thm " rests on no sorry")))
      (testing "the model agrees with the function on Jolt"
        (let [{:keys [counts]} (s/check-model f jolt-f lists)]
          (is (zero? (:model-bug counts)))
          (is (= (count lists) (:agree counts)) "a conforming model answers every input"))))))

(deftest throwing-list-functions-do-not-conform
  (doseq [[f _ _ src witness] not-conforming]
    (testing (str f)
      (is (thrown? Exception (binding [a/*verbose* false] (b/prove-conforms! f []))))
      (is (= :tested (b/status f)))
      (let [{:keys [counts]} (s/check-model f (eval src) [witness])]
        (is (= 1 (:throws counts)) "no claim where Clojure throws")))))
