(ns writ.spec-demo.quint-denom-trace
  "quint's examples/cosmos/ics20/denomTrace.qnt (Apache-2.0, Copyright 2023 Informal
  Systems): an ICS-20 denomination's trace of hops, {:path [{:port :channel} ..]
  :base-denom s}, as a token moves between chains.  module denomTraceSimulation's state
  is {:trace :channel-topology {chain {chain channel}} :counter}, before its topology is
  drawn {}.")

(defn- moving-back-along-trace?
  "movingBackAlongTrace."
  [denom-trace hop-source]
  (and (>= (count (:path denom-trace)) 1) (= (first (:path denom-trace)) hop-source)))

(defn- update-trace
  "updateTrace."
  [moving-back denom-trace hop-destination]
  (if moving-back
    {:base-denom (:base-denom denom-trace) :path (vec (rest (:path denom-trace)))}
    {:base-denom (:base-denom denom-trace) :path (into [hop-destination] (:path denom-trace))}))

(def chains #{"A" "B" "C"})

(def transfer-sequence
  "transferSequence: round the three chains one way, then back."
  [["A" "B"] ["B" "C"] ["C" "A"] ["A" "C"] ["C" "B"] ["B" "A"]])

(defn- transfer
  "denomTraceTest's Transfer: the token goes from source to dest over topology."
  [denom-trace topology source dest]
  (let [back (moving-back-along-trace? denom-trace {:port "transfer" :channel (get-in topology [source dest])})]
    (update-trace back denom-trace {:port "transfer" :channel (get-in topology [dest source])})))

(defn- init [_] [:ready {}])

(defn start
  "denomTraceSimulation's `init`, with the topology drawn."
  [topology]
  {:trace {:base-denom "denom" :path []} :channel-topology topology :counter 0})

(defn step
  "denomTraceSimulation's `step`: the next transfer of the sequence."
  [s]
  (let [[source dest] (get transfer-sequence (:counter s))]
    (assoc s :trace (transfer (:trace s) (:channel-topology s) source dest) :counter (inc (:counter s)))))
