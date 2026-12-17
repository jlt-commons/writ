(ns writ.spec-demo.jar-odd
  "Fns over an agent, `jar`, and an atom, `seen`, for the state rewrite's tests: what it
  reads as a send held in the agent's queue, and what it refuses.")

(def jar (agent 0))
(def seen (atom 0))

(defn- add [x n] (+ x n))

(defn tip [n] (send jar + n) (swap! seen inc) [:ok n])

(defn tips [n] (send jar add n) (send-off jar add (inc n)) (when (pos? n) (send jar + n)) n)

(defn peek-then-tip [n] (if (< @jar 10) (do (send jar + n) :sent) :full))

(defn tip-then-peek [n] (send jar + n) @jar)

(defn peeks [] (+ @jar @jar))

(defn sends-back [n] (send jar + n))

(defn lambda [n] (send jar (fn [x] (+ x n))) n)

(defn via-helper [n] (tip n) @seen)

(defn tip-then-helper-peeks [n] (send jar + n) (peeks))

;; steps over {:n Nat}, for the static checks over an agent's uses

(defn tip-step [{:keys [n] :as m}] (send jar + n) [:ok m])

(defn peek-step [{:keys [n] :as m}] [:ok (assoc m :n (+ n @jar))])

(defn peek-after [{:keys [n] :as m}] (send jar + n) [:ok (assoc m :low (< @jar 3))])

(defn subtract [{:keys [n] :as m}] (send jar - n) [:ok m])

(defn- nosy
  "An action that reads `seen`, which a step may change at once with it."
  [x n]
  (+ x n @seen))

(defn send-nosy [{:keys [n] :as m}] (send jar nosy n) [:ok m])
