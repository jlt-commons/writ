(ns writ.termination-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.lower :as l]
            [writ.termination :as t]))

(defn- lower [form locals]
  (binding [l/*locals* (set locals)]
    (l/lower form)))

(deftest renders-supported-lowered-forms
  (is (= 1 (t/form {:op :lit :val 1})))
  (is (= 'n (t/form {:op :ref :name 'n})))
  (is (= '(clojure.core/+ n 1)
         (t/form (lower '(clojure.core/+ n 1) '[n]))))
  (is (= '[n 1] (t/form (lower '[n 1] '[n]))))
  (is (= '{:n n} (t/form (lower '{:n n} '[n]))))
  (is (= '#{n 1} (t/form (lower '#{n 1} '[n]))))
  (is (= '(if (pos? n) (dec n) n)
         (t/form (lower '(if (pos? n) (dec n) n) '[n]))))
  (is (= '(let [x (dec n)] x)
         (t/form (lower '(let [x (dec n)] x) '[n]))))
  (is (= '(do (pos? n) n)
         (t/form (lower '(do (pos? n) n) '[n]))))
  (is (= '(case n 0 :zero 1 :one :other)
         (t/form (lower '(case n 0 :zero 1 :one :other) '[n])))))

(deftest rejects-unsupported-lowered-forms
  (let [e (try
            (t/form (lower '(fn [x] x) '[]))
            nil
            (catch clojure.lang.ExceptionInfo e e))]
    (is (some? e))
    (is (= :fn (:termination/unsupported-node (ex-data e))))))

(def obligation
  {:fn 'f
   :kind :decreases
   :ordinal 1
   :params '[n m]
   :args [(lower '(dec n) '[n m]) (lower 'm '[n m])]
   :path [[(lower '(pos? n) '[n m]) true]]
   :measures '[(* n n) (count m)]
   :requires '(fn [n m] (<= 0 n))
   :nat-index 0})

(def signature
  {:params '[Nat (List Nat)] :ret 'Nat})

(deftest builds-a-lexicographic-decrease-law
  (let [law (t/law obligation signature)]
    (is (= 'f:decreases:1 (:name law)))
    (is (= '(forall [n Nat]
             (forall [m (List Nat)]
               (=> (and (pos? n) (<= 0 n))
                   (or
                     (and (<= 0 (* (dec n) (dec n)))
                          (< (* (dec n) (dec n)) (* n n)))
                     (and (= (* (dec n) (dec n)) (* n n))
                          (<= 0 (count m))
                          (< (count m) (count m)))))))
           (:prop law)))
    (is (:guard-law law))
    (is (:termination law))
    (is (= {:require :proved} (:opts law)))
    (is (re-find #"dec n" (:explain law)))))

(deftest companion-laws-share-the-path-and-call-identity
  (let [requires-law (t/law (assoc obligation :kind :requires) signature)
        nat-law (t/law (assoc obligation :kind :nat) signature)]
    (is (= 'f:requires:1 (:name requires-law)))
    (is (= 'f:nat:1 (:name nat-law)))
    (is (= '(forall [n Nat]
             (forall [m (List Nat)]
               (=> (and (pos? n) (<= 0 n)) (<= 0 (dec n)))))
           (:prop requires-law)))
    (is (= (:prop requires-law) (:prop nat-law)))))

(deftest substitution-cannot-capture-temporary-looking-user-names
  (let [p 'termination-temp-0
        o {:fn 'f :kind :decreases :ordinal 2
           :params [p]
           :args [(lower (list 'dec p) [p])]
           :path []
           :measures [(list '* p p)]}
        law (t/law o {:params '[Nat] :ret 'Nat})]
    (is (= (list 'forall [p 'Nat]
                 (list 'and
                       (list '<= 0 (list '* (list 'dec p) (list 'dec p)))
                       (list '< (list '* (list 'dec p) (list 'dec p)) (list '* p p))))
           (:prop law)))))
