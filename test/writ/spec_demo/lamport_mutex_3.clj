(ns writ.spec-demo.lamport-mutex-3
  "quint's examples/classic/distributed/LamportMutex/LamportMutex.qnt (Apache-2.0, Copyright
  2022 Informal Systems), after the TLA+ examples' LamportMutex.tla (Lamport, Time, Clocks
  and the Ordering of Events in a Distributed System, CACM 1978).  The state {:clock {p c}
  :req {p {q c}} :ack {p #{q}} :crit #{p} :network {p {q [msg ..]}}}, a message {:mtype
  :clock}; each action a guard and an effect, as the .qnt writes them (ReceiveRequest tests
  network[p][q] and reads network[q][p], as the .qnt does; a head of an empty channel is no
  message, so the action is not enabled).")

(def n 3)

(def procs (set (range 1 (inc n))))

(defn- per [f] (into {} (for [p procs] [p (f p)])))

(defn- init
  "quint's `Init`."
  [_]
  [:ready {:clock (per (constantly 0))
           :req (per (fn [_] (per (constantly 0))))
           :ack (per (constantly #{}))
           :network (per (fn [_] (per (constantly []))))
           :crit #{}}])

(def ^:private ack-message {:mtype :ack :clock 0})
(def ^:private rel-message {:mtype :rel :clock 0})

(defn- broadcast [network s m]
  (per (fn [r] (if (= r s) (get-in network [s r]) (conj (get-in network [s r]) m)))))

(defn- beats?
  "quint's beats, as the .qnt has it."
  [{:keys [req]} p q]
  (or (= 0 (get-in req [p q])) (< (get-in req [p p]) (get-in req [p q]))
      (= (get-in req [p p]) (get-in req [p q])) (< p q)))

(defn can-request? [s p] (= 0 (get-in s [:req p p])))
(defn request [s p]
  (-> s
      (assoc-in [:req p p] (get-in s [:clock p]))
      (assoc-in [:network p] (broadcast (:network s) p {:mtype :req :clock (get-in s [:clock p])}))
      (assoc-in [:ack p] #{p})))

(defn can-receive-request? [s p q]
  (and (seq (get-in s [:network p q]))
       (= :req (:mtype (first (get-in s [:network q p]))))))
(defn receive-request [s p q]
  (let [c (:clock (first (get-in s [:network q p])))]
    (-> s
        (assoc-in [:req p q] c)
        (update-in [:clock p] #(if (> c %) (inc c) (inc %)))
        (update-in [:network q p] #(vec (rest %)))
        (update-in [:network p q] conj ack-message))))

(defn can-receive-ack? [s p q] (= :ack (:mtype (first (get-in s [:network p q])))))
(defn receive-ack [s p q]
  (-> s (update-in [:network p q] #(vec (rest %))) (update-in [:ack p] conj q)))

(defn can-enter? [s p] (and (= procs (get-in s [:ack p])) (every? #(beats? s p %) procs)))
(defn enter [s p] (update s :crit conj p))

(defn can-exit? [s p] (contains? (:crit s) p))
(defn exit [s p]
  (-> s
      (update :crit disj p)
      (assoc-in [:network p] (broadcast (:network s) p rel-message))
      (assoc-in [:req p p] 0)
      (assoc-in [:ack p] #{})))

(defn can-receive-release? [s p q] (= :rel (:mtype (first (get-in s [:network p q])))))
(defn receive-release [s p q]
  (-> s (assoc-in [:req p q] 0) (update-in [:network p q] #(vec (rest %)))))
