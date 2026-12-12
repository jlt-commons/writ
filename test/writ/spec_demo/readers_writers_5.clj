(ns writ.spec-demo.readers-writers-5
  "quint's examples/classic/distributed/ReadersWriters/ReadersWriters.qnt (Apache-2.0,
  Copyright 2022 Informal Systems), after the TLA+ examples' ReadersWriters.tla: readers and
  writers served in the order of a queue.  The state {:readers #{actor} :writers #{actor}
  :waiting [[kind actor] ..]}, each action a guard and an effect.")

(def actors
  "quint's Actors, 1.to(NumActors), at NumActors = 5 (ReadersWriters_5)."
  #{1 2 3 4 5})

(defn- init
  "quint's `Init`."
  [_]
  [:ready {:readers #{} :writers #{} :waiting []}])

(defn- waiting-to [s kind] (set (keep (fn [[k a]] (when (= k kind) a)) (:waiting s))))

(defn can-try-read? [s actor] (not (contains? (waiting-to s :read) actor)))
(defn try-read [s actor] (update s :waiting conj [:read actor]))

(defn can-try-write? [s actor] (not (contains? (waiting-to s :write) actor)))
(defn try-write [s actor] (update s :waiting conj [:write actor]))

(defn can-read-or-write?
  "quint's ReadOrWrite guard: someone waits, no one writes, and a writer at the head finds
  no reader."
  [s]
  (and (seq (:waiting s)) (empty? (:writers s))
       (let [[kind] (first (:waiting s))]
         (or (= :read kind) (empty? (:readers s))))))

(defn read-or-write [s]
  (let [[kind actor] (first (:waiting s))
        s (update s :waiting #(vec (rest %)))]
    (if (= :read kind)
      (update s :readers conj actor)
      (update s :writers conj actor))))

(defn can-stop? [s actor] (or (contains? (:readers s) actor) (contains? (:writers s) actor)))
(defn stop [s actor]
  (if (contains? (:readers s) actor)
    (update s :readers disj actor)
    (update s :writers disj actor)))
