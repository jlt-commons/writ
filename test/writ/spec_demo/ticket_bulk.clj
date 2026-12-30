(ns writ.spec-demo.ticket-bulk
  "ticket-chain with calls the graph has no edge for where writ does not
  read them: `reserve` sends one seat straight to `issue`, with a value too
  large to spell, and `pay` goes back to `reserve` after more rounds of a
  loop than writ follows.  `sell` is a driver that ends in such a call.")

(def ^:private taken
  "The seats already sold."
  #{1 2})

(declare reserve)

(defn issue [{:keys [seat receipt]}]
  [:issued {:seat seat :receipt receipt}])

(defn pay [order]
  (cond
    (= 3 (:seat order)) (loop [n 0]
                          (if (< n 40)
                            (recur (inc n))
                            (reserve order)))
    (>= (:paid order) 50) (issue {:seat (:seat order) :receipt (:paid order)})
    :else [:short {:seat (:seat order) :owed (- 50 (:paid order))}]))

(defn reserve [order]
  (cond
    (contains? taken (:seat order)) [:taken {:seat (:seat order)}]
    (= 7 (:seat order))
    (let [a [order order] b [a a] c [b b] d [c c] e [d d] f [e e] g [f f] h [g g]]
      (issue {:seat (:seat order) :receipt [h h h]}))
    :else (pay order)))

(defn sell [order]
  (let [a [order order] b [a a] c [b b] d [c c] e [d d] f [e e] g [f f] h [g g]]
    (issue {:seat (:seat order) :receipt [h h h]})))
