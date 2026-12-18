(ns writ.spec-demo.quint-prisoners
  "quint's examples/puzzles/prisoners/prisoners.qnt (Apache-2.0, Copyright 2023 Informal
  Systems), derived from the TLA+ Examples' Prisoners.tla, at its instance prisoners3:
  prisoners A, B and C, A the counter.  The state is {:a-up bool :b-up bool :times {p n}
  :count n}, :times over the two non-counters.")

(def non-counters #{"B" "C"})

(defn- init
  "quint's `init`: both switches drawn (the input), no prisoner has switched, count 0."
  [{:keys [a-up b-up]}]
  [:ready {:a-up a-up :b-up b-up :times {"B" 0 "C" 0} :count 0}])

(defn non-counter-step
  "nonCounterStep(p): p moves switch A up if it is down and p has done so less than twice;
  else p flips switch B."
  [s p]
  (if (and (not (:a-up s)) (< (get-in s [:times p]) 2))
    (-> s (assoc :a-up true) (update-in [:times p] inc))
    (update s :b-up not)))

(defn counter-step
  "counterStep: the counter moves switch A down and counts, or flips switch B."
  [s]
  (if (:a-up s)
    (-> s (assoc :a-up false) (update :count inc))
    (update s :b-up not)))
