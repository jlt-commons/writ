(ns writ.spec-demo.reliablebc-spec
  "quint's ReliableBroadcast/reliablebc.qnt, model checked from each of the 8 initial states
  its init draws (receivers a subset of Proc, x from Domain): correctness (safety and
  reliability) and IndInv hold in every reachable state, as `quint verify reliablebc.qnt
  --inductive-invariant IndInv` proves.  quint's step draws m from p's inbox, and its
  oneOf of an empty set disables the step; and the input None or Some(m.payload)."
  (:require [writ.spec :refer [spec graph on invariant model-check]]
            [writ.spec-demo.reliablebc :as rb]))

(spec writ.spec-demo.reliablebc
  "Broadcast a value reliably to two processes."
  {:in  {:receivers (Set (Or 1 2)) :x (Or "hello" "goodbye")}
   :out {}})

(graph
  init   {:ready system}
  system {:sends system, :receives system})

(on system {:with {p rb/procs}}
  {:sends {:when (fn [s {:keys [p]}] (rb/sending? (get-in s [:system p])))
           :by   (fn [s {:keys [p]}] (rb/send-next s p))}})

(on system {:with {p rb/procs m (fn [s] (:network s)) input? #{false true}}}
  {:receives {:when (fn [s {:keys [p m]}] (and (not (rb/sending? (get-in s [:system p]))) (= p (:receiver m))))
              :by   (fn [s {:keys [p m input?]}] (rb/receive s p m input?))}})

(defn- tag [st] (if (vector? st) (first st) st))

(defn- sent-by [s p] (filter (fn [m] (= p (:sender m))) (:network s)))

(defn values-broadcast [s] (set (map :payload (sent-by s rb/initial-sender))))

(defn safety
  "Only a value the initial sender sent is delivered."
  [s]
  (every? (fn [p] (every? (fn [v] (or (not= [:delivered v] (get-in s [:system p :s]))
                                      (contains? (values-broadcast s) v)))
                          rb/domain))
          rb/procs))

(defn reliability
  "A process that delivered has sent to every process."
  [s]
  (every? (fn [p] (or (not= :delivered (tag (get-in s [:system p :s])))
                      (= (count rb/procs) (count (sent-by s p)))))
          rb/procs))

(defn sender-in-good-state [s]
  (every? (fn [p] (every? (fn [m] (or (not= p (:sender m))
                                      (contains? #{[:send-to-all (:payload m)] [:delivered (:payload m)]}
                                                 (get-in s [:system p :s]))))
                          (:network s)))
          rb/procs))

(defn number-of-sent-messages-matches [s]
  (every? (fn [p] (let [l (get-in s [:system p])]
                    (or (not= :send-to-all (tag (:s l)))
                        (if (zero? (:send-to l))
                          (= (count rb/procs) (count (sent-by s p)))
                          (= (dec (:send-to l)) (count (sent-by s p)))))))
          rb/procs))

(defn no-made-up-values [s]
  (every? (fn [p] (let [st (get-in s [:system p :s])]
                    (or (not= :send-to-all (tag st)) (contains? (values-broadcast s) (second st)))))
          rb/procs))

(defn messages-sent-in-order [s]
  (every? (fn [m] (or (not (and (> (:receiver m) 1) (not= rb/initial-sender (:sender m))))
                      (contains? (:network s) (assoc m :receiver (dec (:receiver m))))))
          (:network s)))

(invariant correctness {system (fn [s] (and (safety s) (reliability s)))})

(invariant ind-inv {system (fn [s] (and (sender-in-good-state s) (number-of-sent-messages-matches s)
                                        (no-made-up-values s) (messages-sent-in-order s)
                                        (safety s) (reliability s)))})

(model-check {})
