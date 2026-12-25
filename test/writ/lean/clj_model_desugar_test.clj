(ns writ.lean.clj-model-desugar-test
  "writ.lower's desugarings of for, doseq and dotimes held to the kernel model of the form
  they replace (writ-x9d.6).

  `for`: lower's map/filter/mapcat form and the kernel route's model of the original `for`
  (writ.lean.clj-model.comprehension) are kernel-checked equal for every input, the body and
  tests any functions of the model's function sort. Jolt's own expansion of `for` is not in
  the model (a lazy seq built from chunk buffers: make-lazy-seq, chunk-first, …), so the
  model of the original is the kernel route's.

  `doseq` and `dotimes`: no model of the original exists. Jolt's expansions walk chunks
  (__chunk-vec, …) and coerce with `long`; both run their body only for its effects, a body
  of several forms the model refuses (:multi-form-body), and so is lower's loop. Each refusal
  is pinned here, so a model that comes to cover one shows up."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.rules :as kr]
            [writ.lean.clj-model.translate :as tr]
            [writ.lean.core :as a]
            [writ.lower :as l]))

(defn- lowered [f]
  (case (first f)
    for (@#'l/for-seq (second f) (nth f 2))
    doseq (@#'l/doseq-loop (second f) (drop 2 f))
    dotimes (@#'l/dotimes-loop (first (second f)) (second (second f)) (drop 2 f))))

(defn- refusal [params body fn-params]
  (try (tr/translate (list 'fn params body) 'clojure.core nil {:fn-params fn-params}) nil
       (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))

(def ^:private for-shapes
  "[params form fn-params]: f, p, g functions of the model's sort."
  '[[[f xs] (for [x xs] (f x)) {0 1}]
    [[f p xs] (for [x xs :when (p x)] (f x)) {0 1 1 1}]
    [[f p q xs] (for [x xs :when (p x) :when (q x)] (f x)) {0 1 1 1 2 1}]
    [[f g xs] (for [x xs :let [y (g x)]] (f y)) {0 1 1 1}]
    [[f xs ys] (for [x xs y ys] (f x y)) {0 2}]
    [[f p xs ys] (for [x xs :when (p x) y ys] (f x y)) {0 2 1 1}]])

(defn- equal-models?
  "Does the kernel prove the models of (fn params a) and (fn params b) equal at every input?"
  [i params a b fn-params]
  (kr/in-session
   (fn []
     (let [na (str "LowerA" i ".clj") nb (str "LowerB" i ".clj")
           da (tr/model-defn na (list 'fn params a) 'clojure.core nil {:fn-params fn-params})
           db (tr/model-defn nb (list 'fn params b) 'clojure.core nil {:fn-params fn-params})
           binders (nth da 2)
           args (take-nth 3 binders)]
       (m/eval-forms! [da db])
       (try
         (binding [a/*verbose* false]
           (a/prove-theorem (symbol (str "Lower" i ".agree")) binders
                            (list '= '(Option CljM.V) (list* (symbol na) args) (list* (symbol nb) args))
                            '[(rfl)] {:env (a/env)})
           true)
         (catch Throwable _ false))))))

(deftest lower-for-agrees-with-the-model-of-for
  (doseq [[i [params form fp]] (map-indexed vector for-shapes)]
    (testing (pr-str form)
      (is (= :unmodelled-fn (refusal params (macroexpand-1 form) fp)) "Jolt's expansion is outside the model")
      (is (equal-models? i params form (lowered form) fp)))))

(deftest a-wrong-desugaring-is-refused
  ;; the :when dropped
  (is (not (equal-models? 100 '[f p xs] '(for [x xs :when (p x)] (f x)) '(map (fn [x] (f x)) xs) {0 1 1 1})))
  ;; the groups' order swapped
  (is (not (equal-models? 101 '[f xs ys] '(for [x xs y ys] (f x y))
                          '(mapcat (fn [y] (map (fn [x] (f x y)) xs)) ys) {0 2}))))

(deftest doseq-and-dotimes-have-no-model-to-agree-with
  (testing "doseq: the original, Jolt's expansion and lower's loop are all refused"
    (let [form '(doseq [x xs] (f x))]
      (is (= :multi-form-body (refusal '[f xs] form {0 1})))
      (is (= :multi-form-body (refusal '[f xs] (macroexpand-1 form) {0 1})))
      (is (= :multi-form-body (refusal '[f xs] (lowered form) {0 1})))))
  (testing "dotimes: the original coerces with long, lower's loop runs its body for effects"
    (let [form '(dotimes [i n] (f i))]
      (is (= :unmodelled-fn (refusal '[f n] form {0 1})))
      (is (= :multi-form-body (refusal '[f n] (lowered form) {0 1}))))))
