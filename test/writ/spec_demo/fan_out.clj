(ns writ.spec-demo.fan-out
  "Three branches of two steps each, run at once in futures, and their
  counts summed: the branches' positions may run in 34650 orders.")

(defn start [{:keys [n]}]
  (if (pos? n)
    [:ok {:n n}]
    [:bad {:error :bad-n}]))

(defn a1 [x] [:ok x])
(defn a2 [x] [:ok (update x :n inc)])
(defn b1 [x] [:ok x])
(defn b2 [x] [:ok (update x :n + 2)])
(defn c1 [x] [:ok x])
(defn c2 [x] [:ok (update x :n + 3)])

(defn total [[a b c]]
  [:ok {:sum (+ (:n a) (:n b) (:n c))}])

(defn run [req]
  (let [[o v] (start req)]
    (case o
      :bad [:failed v]
      :ok (let [fa (future (let [[_ x] (a1 v)] (a2 x)))
                fb (future (let [[_ x] (b1 v)] (b2 x)))
                fc (future (let [[_ x] (c1 v)] (c2 x)))
                [_ va] @fa
                [_ vb] @fb
                [_ vc] @fc
                [_ t] (total [va vb vc])]
            [:done t]))))
