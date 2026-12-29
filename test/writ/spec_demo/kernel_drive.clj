(ns writ.spec-demo.kernel-drive
  "Fixtures for writ.lean.clj-model-drive-test: effects-as-values cores and recursive callees
   taking higher-order function arguments."
  (:require [writ.spec :as spec]
            [writ.spec-demo.vend :as vend]))

;; ── Effects-as-values cores ────────────────────────────────────────────────────────────

(defn multi-start [x]
  [:Do [:Fetch x] [:S1 x]])

(defn multi-step [st reply]
  (case (first st)
    :S1 (if (= :ok reply)
          [:Do [:Check (second st)] [:S2 (second st)]]
          [:Done [:Failed :s1]])
    :S2 (if (= :ok reply)
          [:Do [:Commit (second st)] [:S3 (second st)]]
          [:Done [:Failed :s2]])
    :S3 [:Done [:Committed (second st) reply]]))

(defn bad-after-one-step [_st _reply]
  [:Do :only-two])

(defn spin-step [_st _reply]
  [:Do :tick 0])

(defn step-1000 [st _reply]
  (if (< st 1000)
    [:Do st (inc st)]
    [:Done :finished]))

(defn count-spin-step [st _reply]
  [:Do st (inc st)])

(defn run-vend-ok [s q c a]
  (spec/drive (vend/start s q c a) vend/step (fn [_req] :ok)))

;; ── Recursive callees taking higher-order function arguments ───────────────────────────

(defn apply-n [n f x]
  (if (zero? n) x (recur (dec n) f (f x))))

(defn drop-rest-apply [f n & xs]
  (if (zero? n)
    (f (count xs))
    (recur f (dec n) (next xs))))

(defn fixed-vs-variadic
  ([f] 42)
  ([f & xs]
   (if (empty? xs)
     (fixed-vs-variadic f)
     (+ (f (first xs))
        (if (next xs)
          (fixed-vs-variadic f (second xs))
          (fixed-vs-variadic f))))))

(defn hof-to-val-arity
  ([x] (+ x 10))
  ([n f x]
   (if (zero? n)
     (hof-to-val-arity x)
     (hof-to-val-arity (dec n) f (f x)))))

(defn fixed-vs-variadic-val
  ([x] (+ x 100))
  ([x & xs]
   (if (next xs)
     (+ x (fixed-vs-variadic-val (first xs) (second xs)))
     (+ x (fixed-vs-variadic-val (first xs))))))

(defn all-match? [p xs]
  (if (seq xs)
    (and (p (first xs)) (all-match? p (next xs)))
    true))

(defn my-drive [s step respond]
  (cond
    (and (vector? s) (= :Done (first s))) (second s)
    (and (vector? s) (= :Do (first s)) (= 3 (count s)))
    (my-drive (step (nth s 2) (respond (second s))) step respond)
    :else :malformed))

(defn fold-down
  ([n f] (fold-down n f 0))
  ([n f acc] (if (zero? n) acc (fold-down (dec n) f (f acc n)))))

(declare pong)

(defn ping [n f x]
  (if (zero? n) x (pong (dec n) f (f x))))

(defn pong [n f x]
  (if (zero? n) x (ping (dec n) f (f x))))

(defn alt-n [n f g x]
  (if (zero? n) x (alt-n (dec n) g f (f x))))

(defn alias-recur [n f x]
  (let [g f]
    (if (zero? n) x (recur (dec n) g (g x)))))

;; ── Invalid recursive HOF callees (must be refused) ────────────────────────────────────

(defn bad-recur [n f x]
  (if (zero? n) x (recur (dec n) (comp f f) (f x))))

(defn bad-self [n f x]
  (if (zero? n) x (bad-self (dec n) (comp f f) (f x))))

(defn bad-shadow [n f x]
  (if (zero? n)
    (f x)
    (let [f dec]
      (recur (dec n) f (f x)))))

(defn bad-rest [x & more]
  [x more])
