(ns writ.spec-demo.lock
  "quint's testFixture/veil/lock.qnt (Apache-2.0, Copyright 2022 Informal
  Systems), as plain fns of the state: a lock that processes take in turn.
  The state is {:stage {p {:at stage :visits n}} :lock :free | [:held-by p]
  :entries n}; each action is a guard and an effect, as quint's `all { guard,
  x' = .. }` is.")

(def procs #{:a :b :c})

(def init
  {:stage {:a {:at :idle :visits 0} :b {:at :idle :visits 0} :c {:at :idle :visits 0}}
   :lock :free
   :entries 0})

(defn can-request? [s p] (= :idle (get-in s [:stage p :at])))
(defn request [s p] (assoc-in s [:stage p :at] :waiting))

(defn can-enter? [s p] (and (= :waiting (get-in s [:stage p :at])) (= :free (:lock s))))
(defn enter [s p]
  (-> s
      (assoc-in [:stage p] {:at :critical :visits (inc (get-in s [:stage p :visits]))})
      (assoc :lock [:held-by p])
      (update :entries inc)))

(defn can-leave? [s p] (= [:held-by p] (:lock s)))
(defn leave [s p] (-> s (assoc-in [:stage p :at] :idle) (assoc :lock :free)))

(defn- start
  "quint's `init`, as a step: the state it makes."
  [_]
  [:ready init])
