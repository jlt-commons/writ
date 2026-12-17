(ns writ.spec-demo.two-layered-cache
  "quint's examples/classic/distributed/TwoLayeredCache/two_layered_cache.qnt (Apache-2.0,
  Copyright 2022 Informal Systems): clients write a counter's next value through two cache
  layers and read it back, L1 falling back to L2 and refilled from it, and L1 may expire.
  The state is {:l1 m :l2 m :num n :history [entry]}, a layer a map from the one key
  \"default\", an entry [:write v] or [:read v].  quint's client pid is drawn and never
  read, so it is left out.")

(def default-key "default")

(def not-found -98)

(defn- init
  "quint's `init`."
  [_]
  [:ready {:l1 {} :l2 {} :num 0 :history []}])

(defn room?
  "step's guard: history.length() < 15, which bounds the state space for TLC."
  [s]
  (< (count (:history s)) 15))

(defn write-cache
  "num' = num + 1, writeCache(pid, num)."
  [{:keys [num] :as s}]
  (-> s
      (assoc :num (inc num))
      (assoc-in [:l1 default-key] num)
      (assoc-in [:l2 default-key] num)
      (update :history conj [:write num])))

(defn read-cache
  "num' = num, readCache(pid): L1's value, else L2's written back to L1, else NotFound."
  [{:keys [l1 l2] :as s}]
  (cond
    (seq l1) (update s :history conj [:read (get l1 default-key)])
    (seq l2) (let [v (get l2 default-key)]
               (-> s (assoc-in [:l1 default-key] v) (update :history conj [:read v])))
    :else (update s :history conj [:read not-found])))

(defn l1-expire
  "l1Expire's l1' = Map(); its other arm, l1' = l1, is a stutter."
  [s]
  (assoc s :l1 {}))
