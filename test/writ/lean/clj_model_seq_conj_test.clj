(ns writ.lean.clj-model-seq-conj-test
  "seq inside and, or, when, cond and not. `and` is `(let [t a] (if t b t))`, so a `(seq s)` in
  a conjunction is the value the test sees; only its truthiness counts there, which the model
  answers for every string (empty?), where it makes no claim on seq's value past the BMP."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.clj-model-support :as s]
            [writ.spec-demo.kernel-conj]))

(use-fixtures :once s/setup)

(def ^:private srcs
  '{conj-and (fn [p s] (if (and p (seq s)) 1 0))
    conj-or (fn [p s] (if (or p (seq s)) 1 0))
    conj-when (fn [p s] (if (when p (seq s)) 1 0))
    conj-cond (fn [p s] (cond (and p (seq s)) 1 (seq s) 2 :else 0))
    conj-not (fn [p s] (if (not (and p (seq s))) 0 1))
    conj-nested (fn [p s] (if (or (and p (seq s)) (and (not p) (empty? s))) 1 0))
    conj-let (fn [p s] (if (let [t (seq s)] (and p t)) 1 0))
    conj-bool (fn [p s] (boolean (and p (seq s))))
    conj-big (fn [p s] (if (and p (seq s)) [(str s "!") (count s) p] {:p p :s s}))})

(def ^:private bmp ["" "a" "abc" (str (char 65535))])
(def ^:private non-bmp ["😀" "a😀" "😀b"])
(def ^:private ps [true false nil 1])

(defn- inputs [ss] (for [p ps s ss] [p s]))

(def ^:private n (atom 0))

(defn- model [k]
  (let [{:keys [name fixed rest?]} (s/define-model! (str "seqconj." k "." (swap! n inc)) (srcs k) 'writ.lean.clj-model-seq-conj-test)]
    [name {:clj-model/fixed fixed :clj-model/rest? rest?}]))

(defn- run [k ins]
  (let [[n arity] (model k)]
    (s/faithfulness n arity (eval (srcs k)) ins)))

(deftest seq-in-a-test-is-answered-on-every-string
  (doseq [k '[conj-and conj-or conj-when conj-cond conj-not conj-nested conj-let conj-bool]]
    (let [{:keys [counts] :as r} (run k (inputs (concat bmp non-bmp [nil])))]
      (is (zero? (:model-bug counts)) (str k " " (pr-str r)))
      (is (= (* (count ps) (+ 1 (count bmp) (count non-bmp))) (:agree counts)) (str k " " (pr-str r))))))

(deftest a-scalar-seq-throws-on-throws-and-the-model-claims-nothing
  (doseq [k '[conj-and conj-or conj-when conj-cond conj-not conj-nested conj-let conj-bool]]
    (let [{:keys [counts] :as r} (run k (inputs [5 :k]))]
      (is (zero? (:model-bug counts)) (str k " " (pr-str r)))
      (is (zero? (:no-claim counts)) (str k " " (pr-str r)))
      (is (pos? (:throws counts)) (str k " " (pr-str r))))))

(deftest large-branches-stay-faithful
  (let [{:keys [counts] :as r} (run 'conj-big (inputs (concat bmp non-bmp [nil 5])))]
    (is (zero? (:model-bug counts)) (pr-str r))
    (testing "count past the BMP stays unclaimed, the rest is answered"
      (is (<= (:no-claim counts) (* 2 (count non-bmp))) (pr-str r)))))

;; ── Laws ────────────────────────────────────────────────────────────────────────────────

(def ^:private K 'writ.spec-demo.kernel-conj)

(defn- check [prop]
  (kl/ensure-session!)
  (kl/check-law K 'law prop {} {:budget-ms 600000}))

(def ^:private true-laws
  '[;; the law from writ-p7q
    (forall [x {:user-id Int :token String}]
      (if (and (pos? (:user-id x)) (seq (:token x)))
        (= :authorized (first (writ.spec-demo.kernel-conj/validate-session x)))
        true))
    (forall [x {:user-id Int :token String}]
      (if (or (neg? (:user-id x)) (seq (:token x)))
        true
        (= :unauthorized (first (writ.spec-demo.kernel-conj/validate-session x)))))
    (forall [x {:user-id Int :token String}]
      (if (when (pos? (:user-id x)) (seq (:token x)))
        (= :authorized (first (writ.spec-demo.kernel-conj/validate-session x)))
        true))
    (forall [x {:user-id Int :token String}]
      (cond (and (pos? (:user-id x)) (seq (:token x))) (= :authorized (first (writ.spec-demo.kernel-conj/validate-session x)))
            (seq (:token x)) (= :authorized (first (writ.spec-demo.kernel-conj/validate-session x)))
            :else (= :unauthorized (first (writ.spec-demo.kernel-conj/validate-session x)))))
    (forall [a String b String]
      (if (and (seq a) (seq b)) (writ.spec-demo.kernel-conj/both? a b) true))
    (forall [a String b String]
      (= (writ.spec-demo.kernel-conj/both? a b) (boolean (and (seq a) (seq b)))))
    (forall [x {:user-id Int :token String}]
      (if (not (and (pos? (:user-id x)) (seq (:token x))))
        true
        (= :authorized (first (writ.spec-demo.kernel-conj/validate-session x)))))])

(deftest seq-in-a-conjunction-is-kernel-checked
  (doseq [prop true-laws]
    (let [r (check prop)]
      (is (= :checked (:kernel r)) (str prop " " (:reason r) " " (:detail r))))))

(deftest a-false-law-is-not-checked
  (doseq [prop '[(forall [x {:user-id Int :token String}]
                   (if (and (pos? (:user-id x)) (seq (:token x)))
                     (= :unauthorized (first (writ.spec-demo.kernel-conj/validate-session x)))
                     true))
                 (forall [a String b String]
                   (= (writ.spec-demo.kernel-conj/both? a b) (boolean (or (seq a) (seq b)))))]]
    (is (not= :checked (:kernel (check prop))) (pr-str prop))))
