(ns writ.spec-demo.quint-semaphore-env
  "Quint's semaphore (quint/testFixture/veil/semaphore.qnt, Apache-2.0, Copyright 2022
  Informal Systems) as the environment drives it: its two vars are atoms, and its actions,
  enter and leave, are guards over them and effects on them, for an `on` to pick with
  nondet, as semaphore.qnt's `step` does.")

;; var critical: Set[str]; var free: bool
(def critical (atom #{}))
(def free (atom true))

(defn start
  "action init: the vars as their defs give them."
  [_]
  [:ready nil])

;; action enter(p) = all { free, critical' = critical.union(Set(p)), free' = false }
(defn can-enter? [] @free)

(defn enter [v p]
  (swap! critical conj p)
  (reset! free false)
  v)

;; action leave(p) = all { critical.contains(p), critical' = critical.exclude(Set(p)), free' = true }
(defn can-leave? [p] (contains? @critical p))

(defn leave [v p]
  (swap! critical disj p)
  (reset! free true)
  v)
