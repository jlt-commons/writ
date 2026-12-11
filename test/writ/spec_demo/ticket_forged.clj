(ns writ.spec-demo.ticket-forged
  "Selling a ticket through drivers that tamper with what passes between
  the steps: `forge` hands pay a value of its own, `pad` adds to what
  reserve passes on, `trim` leaves part of it out, `spin` adds to it on
  the way round a loop, and `skim` starts reserve on something other
  than its input.  `sell` passes each value on as it is.")

(def ^:private taken #{1 2})

(defn reserve [{:keys [seat paid]}]
  (if (contains? taken seat)
    [:taken {:seat seat}]
    [:held {:seat seat :paid paid}]))

(defn pay [{:keys [seat paid]}]
  (if (>= paid 50)
    [:paid {:seat seat :receipt paid}]
    [:short {:seat seat :owed (- 50 paid)}]))

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn sell [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay v)]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn forge [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay {:seat (:seat order) :paid 100})]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn pad [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay (assoc v :paid 100))]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn trim [order]
  (let [[o v] (reserve order)]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay v)]
              (case o2
                :short [:refused (select-keys p [:seat])]
                :paid (let [[_ t] (issue p)] [:booked t]))))))

(defn spin [order]
  (loop [state :reserve, x order]
    (case state
      :reserve (let [[o v] (reserve x)]
                 (case o :held (recur :pay (assoc v :paid 100)) :taken [:refused v]))
      :pay (let [[o v] (pay x)]
             (case o :paid (recur :issue v) :short [:refused v]))
      :issue (let [[_ v] (issue x)] [:booked v]))))

(defn skim [order]
  (let [[o v] (reserve (assoc order :paid 0))]
    (case o
      :taken [:refused v]
      :held (let [[o2 p] (pay v)]
              (case o2
                :short [:refused p]
                :paid (let [[_ t] (issue p)] [:booked t]))))))
