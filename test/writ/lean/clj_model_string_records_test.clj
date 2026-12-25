(ns writ.lean.clj-model-string-records-test
  "Closed records keyed by strings and integers at the kernel (writ-c7d.173): quint's ports
  key a state's maps by process names, (Closed {\"p1\" T ...}), modelled as a keyword-keyed
  closed record is, a vumap of its entries, each key its literal.  A false law of each shape
  is refused; a string key and a keyword of the same name are two keys; and the encoding
  of a record in a set keeps its keys apart (it read \"p1\" and \"q1\" as one keyword, :1)."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.clj-model.laws :as kl]
            [writ.lean.core-support :as core-support]
            [writ.spec-demo.kernel-laws]))

(use-fixtures :once core-support/isolated-session)

(def ^:private tenv
  (let [closed (fn [base] {:var 'x :base base :pred (list 'writ.spec/closed? 'x (set (keys base)))})]
    {:writ.spec/refines
     {'SR (closed '{"p1" Int "p2" Int})
      'S1 (closed '{"p1" Int})
      'K1 (closed '{:p1 Int})
      'PQ (closed '{"p1" Bool "q1" Bool})
      'IR (closed '{0 Int 1 Int})
      'MX (closed '{:p1 Int "p1" Int})}}))

(defn- status [prop]
  (kl/ensure-session!)
  (:kernel (kl/check-law 'writ.spec-demo.kernel-laws 'string-records prop tenv
                         {:max-heartbeats 1000000 :timeout-ms 300000})))

(deftest a-string-keyed-closed-record-is-its-entries
  (is (= :checked (status '(forall [m SR] (= m {"p1" (get m "p1") "p2" (get m "p2")})))))
  (is (= :checked (status '(forall [m SR] (= 2 (count m))))))
  (is (= :checked (status '(forall [m SR] (= (assoc m "p1" (get m "p1")) m)))))
  (testing "false laws of the same shapes are refused"
    (is (not= :checked (status '(forall [m SR] (= m {"p1" (get m "p1") "p2" 0})))))
    (is (not= :checked (status '(forall [m SR] (= 1 (count m))))))
    (is (not= :checked (status '(forall [m SR] (= (assoc m "p1" 0) m)))))))

(deftest an-integer-keyed-closed-record-is-its-entries
  (is (= :checked (status '(forall [m IR] (= m {0 (get m 0) 1 (get m 1)})))))
  (is (not= :checked (status '(forall [m IR] (= m {0 (get m 1) 1 (get m 0)}))))))

(deftest a-string-key-is-not-the-keyword-of-its-name
  (is (= :checked (status '(forall [a K1 b S1] (not= a b)))))
  (is (not= :checked (status '(forall [a K1 b S1] (= (get a :p1) (get b "p1"))))))
  (is (= :checked (status '(forall [m MX] (= 2 (count m))))))
  (is (= :checked (status '(forall [m MX] (nil? (get m :q1))))))
  (is (not= :checked (status '(forall [m MX] (= (get m :p1) (get m "p1")))))))

(deftest a-record-in-a-set-keeps-its-keys
  ;; the encoder read a key as the keyword of (subs (str k) 1): "p1" was :1, as was "q1"
  (is (= :checked (status '(forall [s (Set S1)] (every? (fn [r] (contains? r "p1")) s)))))
  (is (not= :checked (status '(forall [s (Set S1)] (every? (fn [r] (contains? r "q1")) s)))))
  (is (not= :checked (status '(forall [s (Set S1)] (every? (fn [r] (contains? r :1)) s)))))
  (is (= :checked (status '(forall [s (Set PQ)] (every? (fn [r] (= 2 (count r))) s)))))
  (is (= :checked (status '(forall [s (Set MX)] (every? (fn [r] (= 2 (count r))) s)))))
  (is (= :checked (status '(forall [s (Set IR)] (every? (fn [r] (contains? r 1)) s)))))
  (is (not= :checked (status '(forall [s (Set IR)] (every? (fn [r] (contains? r 2)) s))))))

(deftest a-record-of-other-keys-is-refused
  (is (= :unsupported-type
         (:reason (kl/check-law 'writ.spec-demo.kernel-laws 'sym-keyed '(forall [m Y] (= m m))
                                {:writ.spec/refines {'Y {:var 'x :base '{a Int} :pred '(writ.spec/closed? x #{a})}}}
                                {})))))

(deftest a-law-naming-none-of-its-binders-is-closed
  ;; an init step's obligation over its input, read as an open record, of a constant Init
  (is (= [] (:params (first (kl/law-fn '(forall [in {}] (= 2 (count {"p1" 0 "p2" 1}))) {})))))
  (is (= :checked (status '(forall [in {}] (= 2 (count {"p1" 0 "p2" 1}))))))
  (is (not= :checked (status '(forall [in {}] (= 1 (count {"p1" 0 "p2" 1}))))))
  (testing "a binder named keeps the others"
    (is (= 2 (count (:codecs (first (kl/law-fn '(forall [x Int, y Int] (= x x)) {}))))))))
