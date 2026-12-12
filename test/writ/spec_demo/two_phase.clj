(ns writ.spec-demo.two-phase
  "quint's testFixture/veil/two_phase_commit_bug.qnt (Apache-2.0, Copyright
  2022 Informal Systems), after Lamport's TwoPhase.tla, as plain fns of the
  state {:rm {rm stage} :tm stage :prepared #{rm} :messages #{msg}}: each
  action a guard and an effect.  A message is :abort, :commit or [:prepared
  rm].")

(def resource-managers #{:rm1 :rm2 :rm3})

(defn- init
  "quint's `init`: every resource manager working, the transaction manager
  in its initial state, nothing prepared or sent."
  [_]
  [:ready {:rm {:rm1 :working, :rm2 :working, :rm3 :working} :tm :init :prepared #{} :messages #{}}])

;; the transaction manager

(defn can-add-prepared? [s rm] (and (= :init (:tm s)) (contains? (:messages s) [:prepared rm])))
(defn add-prepared [s rm] (update s :prepared conj rm))

(defn can-decide-commit? [s] (and (= :init (:tm s)) (= resource-managers (:prepared s))))
(defn decide-commit [s] (-> s (assoc :tm :committed) (update :messages conj :commit)))

(defn can-decide-abort? [s] (= :init (:tm s)))
(defn decide-abort [s] (-> s (assoc :tm :aborted) (update :messages conj :abort)))

;; the resource managers

(defn can-prepare? [s rm] (= :working (get-in s [:rm rm])))
(defn prepare [s rm] (-> s (assoc-in [:rm rm] :prepared) (update :messages conj [:prepared rm])))

(defn can-abort? [s rm] (or (= :working (get-in s [:rm rm])) (contains? (:messages s) :abort)))
(defn abort [s rm] (assoc-in s [:rm rm] :aborted))

(defn can-commit?
  "The fixed protocol: a resource manager commits on a Commit message.
  The bug, two_phase_commit_bug.qnt's, is a guard of `true`."
  [s _rm]
  (contains? (:messages s) :commit))
(defn commit [s rm] (assoc-in s [:rm rm] :committed))
