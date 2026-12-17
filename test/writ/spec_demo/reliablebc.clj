(ns writ.spec-demo.reliablebc
  "quint's examples/classic/distributed/ReliableBroadcast/reliablebc.qnt (Apache-2.0,
  Copyright 2022 Informal Systems; Josef Widder): the folklore reliable broadcast.  A
  process that receives a value first sends it to every process, then delivers it.  The
  state is {:system {p {:s s :send-to n}} :network #{{:sender :receiver :payload}}}, s
  :init, [:send-to-all v] or [:delivered v].")

(def initial-sender 0)

(def procs #{1 2})

(def domain #{"hello" "goodbye"})

(defn- init
  "quint's `init`: the initial sender's value x sent to the processes in receivers (both
  drawn with nondet, here the step's input), every process at Init."
  [{:keys [receivers x]}]
  [:ready {:network (set (map (fn [i] {:sender 0 :receiver i :payload x}) receivers))
           :system {1 {:s :init :send-to 0} 2 {:s :init :send-to 0}}}])

(defn sending?
  "send_in_progress: SendToAll with processes left to send to."
  [l]
  (and (vector? (:s l)) (= :send-to-all (first (:s l))) (pos? (:send-to l))))

(defn send-next
  "step's first arm: p sends its value to the next process."
  [s p]
  (let [l (get-in s [:system p])]
    (-> s
        (update :network conj {:sender p :receiver (:send-to l) :payload (second (:s l))})
        (assoc-in [:system p :send-to] (mod (inc (:send-to l)) (inc (count procs)))))))

(defn- frbc
  "The protocol: Init takes an input value to SendToAll, SendToAll goes to Delivered."
  [s input]
  (cond
    (= :init s) (if (some? input) [:send-to-all input] s)
    (= :send-to-all (first s)) [:delivered (second s)]
    :else s))

(defn receive
  "step's second arm: p reads message m, or nothing (input None, m's payload unused)."
  [s p m input?]
  (let [old (get-in s [:system p :s])
        res (frbc old (when input? (:payload m)))]
    (assoc-in s [:system p] {:s res :send-to (if (and (= :init old) (not= :init res)) 1 0)})))
