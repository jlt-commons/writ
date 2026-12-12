(ns writ.spec-demo.ballot
  "quint's testFixture/veil/ballot.qnt (Apache-2.0, Copyright 2022
  Informal Systems) as plain fns of the state {:votes {p n} :count n}:
  each participant votes once, a vote picking a participant among the
  keys of :votes.")

(def participants #{"alice" "bob" "carol"})

(defn- init
  "quint's `init`: every participant at 0 votes, none counted."
  [_]
  [:ready {:votes (zipmap participants (repeat 0)) :count 0}])

(defn can-vote? [s p] (= 0 (get-in s [:votes p])))
(defn vote [s p] (-> s (assoc-in [:votes p] 1) (update :count inc)))

(defn counted?
  "quint's `counted`: once a vote is counted, a participant has voted."
  [s]
  (or (not (pos? (:count s))) (boolean (some #(= 1 (get-in s [:votes %])) participants))))
