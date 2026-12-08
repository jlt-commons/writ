(ns writ.lean.clj-model-e2e-test
  "End to end: plain Clojure functions translated into the model, a property of each proved by
   the model's default script with no tactics from the user, the theorems re-checked by writ's
   kernel on their own, their axioms free of sorryAx, and the model's answers checked against
   the same functions run on Jolt. The property is conformance at the declared types (the
   model answers, and its answer decodes, on every input) and its consequence `f.spec`:
   `dec (f.clj (enc x)…) = some (f x…)`."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.callees :refer [defmodel]]
            [writ.lean.clj-model-support :as s :refer [lookup]]))

;; a recursive list function: non-tail recursion through `or`
(defmodel any-neg? [xs] (if (seq xs) (or (neg? (first xs)) (any-neg? (next xs))) false))

(def ^:private this-ns 'writ.lean.clj-model-e2e-test)

(def ^:private cases
  "[f params ret source jolt-fn inputs]"
  [['e2e-guard '[x :- Int] 'Int
    '(fn [x] (if (and (< x 1000) (> x -1000)) (* 2 x) 0))
    (fn [x] (if (and (< x 1000) (> x -1000)) (* 2 x) 0))
    [[0] [5] [-999] [999] [1000] [-1000] [Long/MAX_VALUE] [Long/MIN_VALUE]]]
   ['e2e-any-neg '[xs :- (List Int)] 'Bool 'any-neg? any-neg?
    [[[]] [[1 2 3]] [[1 -2 3]] [[-1]] [[0 0 Long/MIN_VALUE]]]]
   ['e2e-map-filter-reduce '[x :- Int, y :- Int] 'Int
    '(fn [x y] (reduce + 0 (filter pos? (map (fn [z] (if (pos? z) 1 0)) [x y]))))
    (fn [x y] (reduce + 0 (filter pos? (map (fn [z] (if (pos? z) 1 0)) [x y]))))
    [[0 0] [1 -1] [5 7] [-3 -4] [Long/MAX_VALUE Long/MIN_VALUE]]]
   ;; A loop testing its elements with `pos?` is not proved: the recursion argument's template
   ;; for the loop state does not keep "every element is a long", so `pos?` of an element is
   ;; `none` in one step. `=` answers on any value, so a search with `=` goes through. (A
   ;; comparison with 7 rather than 0 ran out of memory in simp: an integer's magnitude counts
   ;; toward the fuel `=` unfolds through.)
   ['e2e-loop '[xs :- (List Int)] 'Bool
    '(fn [xs] (loop [s (seq xs)] (cond (nil? s) true (= 0 (first s)) false :else (recur (next s)))))
    (fn [xs] (loop [s (seq xs)] (cond (nil? s) true (= 0 (first s)) false :else (recur (next s)))))
    [[[]] [[1 2 3]] [[1 0 3]] [[0]] [[Long/MAX_VALUE 1]]]]])

(use-fixtures :once
  (fn [f] (s/setup (fn []
                     (doseq [[n params ret src] cases] (b/define-modelled! n params ret src this-ns))
                     (f)))))

(defn- rechecked?
  "Does the kernel accept the theorem `n` again, from its statement and proof alone?"
  [n]
  (let [{:keys [type value]} (lookup n)]
    (env/verifies? (a/env) type value)))

(deftest default-script-proves-each-and-the-kernel-checks-it
  (doseq [[f _ _ _ jolt-f inputs] cases]
    (testing (str f)
      (is (= :proved (binding [a/*verbose* false] (b/prove-conforms! f []))) "no user tactics")
      (is (= :proved (b/status f)))
      (doseq [thm [(str f ".conforms") (str f ".spec")]]
        (is (= :thm (:kind (lookup thm))) thm)
        (is (rechecked? thm) (str thm " kernel-checks on its own"))
        (is (not-any? #{"sorryAx"} (a/collect-axioms thm)) (str thm " rests on no sorry")))
      (testing "the model the theorems speak of agrees with the function on Jolt"
        (let [{:keys [counts]} (s/check-model f jolt-f inputs)]
          (is (zero? (:model-bug counts)))
          (is (= (count inputs) (:agree counts)) "a conforming model answers every input"))))))
