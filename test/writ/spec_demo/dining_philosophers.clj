(ns writ.spec-demo.dining-philosophers
  "quint's examples/classic/distributed/DiningPhilosophers/DiningPhilosophers5.qnt
  (Apache-2.0, Copyright 2022 Informal Systems), Dijkstra's solution at N = 5: the state
  {:forks #{fork} :taken #{[philosopher fork]} :states {philosopher state}}, each action a
  guard and an effect.")

(def n 5)

(def philosophers (set (range n)))

(defn- left-fork [p] p)
(defn- right-fork [p] (mod (inc p) n))

(defn- init
  "quint's `init`: no fork held, every philosopher thinking."
  [_]
  [:ready {:forks #{} :taken #{} :states (zipmap (range n) (repeat :thinking))}])

(defn- can-pick-both? [s p] (not (or (contains? (:forks s) (left-fork p)) (contains? (:forks s) (right-fork p)))))
(defn- can-eat? [s p] (and (contains? (:taken s) [p (left-fork p)]) (contains? (:taken s) [p (right-fork p)])))

(defn can-become-hungry? [s p] (= :thinking (get-in s [:states p])))
(defn become-hungry [s p] (assoc-in s [:states p] :hungry))

(defn can-pick-both-forks? [s p] (and (= :hungry (get-in s [:states p])) (can-pick-both? s p)))
(defn pick-both-forks [s p]
  (-> s
      (update :taken conj [p (left-fork p)] [p (right-fork p)])
      (update :forks conj (left-fork p) (right-fork p))))

(defn can-eat-now? [s p] (and (= :hungry (get-in s [:states p])) (can-eat? s p)))
(defn eat [s p] (assoc-in s [:states p] :eating))

(defn can-release-forks? [s p] (= :eating (get-in s [:states p])))
(defn release-forks [s p]
  (-> s
      (update :taken disj [p (left-fork p)] [p (right-fork p)])
      (update :forks disj (left-fork p) (right-fork p))
      (assoc-in [:states p] :thinking)))
