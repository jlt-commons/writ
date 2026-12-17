(ns writ.spec-demo.quint-teaching-mutex
  "quint's examples/classic/distributed/TeachingConcurrency/mutex.qnt (Apache-2.0,
  Copyright 2022 Informal Systems): two processes increment a shared counter under a lock,
  each reading it in one step and writing it back in the next.  The state is {:counter n
  :lock :free | [:taken p] :local {p {:tmp n :stage stage}}}.")

(def processes #{:p1 :p2})

(defn- init
  "quint's `init`."
  [_]
  [:ready {:counter 0 :lock :free
           :local {:p1 {:tmp 0 :stage :start} :p2 {:tmp 0 :stage :start}}}])

;; all { get_counter(p), aquire_lock(p) }
(defn can-get? [s p] (and (= :start (get-in s [:local p :stage])) (= :free (:lock s))))
(defn get-counter [s p]
  (-> s (assoc-in [:local p] {:stage :incrementing :tmp (:counter s)}) (assoc :lock [:taken p])))

;; all { increment_counter(p), release_lock(p) }
(defn can-increment? [s p] (and (= :incrementing (get-in s [:local p :stage])) (= [:taken p] (:lock s))))
(defn increment [s p]
  (-> s
      (assoc :counter (inc (get-in s [:local p :tmp])))
      (assoc-in [:local p] {:stage :done :tmp 0})
      (assoc :lock :free)))
