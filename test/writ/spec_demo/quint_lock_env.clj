(ns writ.spec-demo.quint-lock-env
  "Quint's lock (quint/testFixture/veil/lock.qnt, Apache-2.0, Copyright 2022 Informal
  Systems) as the environment drives it: the module's three vars are atoms, and each of
  its actions, request, enter and leave, is a guard over them and an effect on them, for
  an `on` to pick with nondet, as lock.qnt's `step` does.  Each takes the process p.")

;; var stage: str -> { at: Stage, visits: int }; var lock: Lock; var entries: int
(def stage (atom {:a {:at :idle :visits 0} :b {:at :idle :visits 0} :c {:at :idle :visits 0}}))
(def lock (atom :free))
(def entries (atom 0))

(defn start
  "action init: the vars as their defs give them."
  [_]
  [:ready nil])

;; action request(p) = all { stage.get(p).at == Idle, stage' = stage.set(p, {...at: Waiting}) }
(defn can-request? [p] (= :idle (get-in @stage [p :at])))

(defn request [v p]
  (swap! stage assoc-in [p :at] :waiting)
  v)

;; action enter(p) = all { stage.get(p).at == Waiting, lock == Free, ... }
(defn can-enter? [p] (and (= :waiting (get-in @stage [p :at])) (= :free @lock)))

(defn enter [v p]
  (swap! stage assoc p {:at :critical :visits (inc (get-in @stage [p :visits]))})
  (reset! lock [:held p])
  (swap! entries inc)
  v)

;; action leave(p) = all { lock == HeldBy(p), ... }
(defn can-leave? [p] (= [:held p] @lock))

(defn leave [v p]
  (swap! stage assoc-in [p :at] :idle)
  (reset! lock :free)
  v)
