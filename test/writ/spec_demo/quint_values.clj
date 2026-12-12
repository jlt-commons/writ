(ns writ.spec-demo.quint-values
  "quint's testFixture/veil/values_scalars.qnt and values_containers.qnt (Apache-2.0,
  Copyright 2022 Informal Systems): one step over a state of each kind of value quint has,
  as EDN.  A record is a map, a tuple and a list are vectors, a set is a set, a map is a
  map, and a variant is its tag, a keyword, or [tag payload].")

(defn- init
  "Both modules' `init`, their vars in one state."
  [_]
  [:ready {:n -1 :b false :r {:who "a" :n 2} :t [3 "x"] :l [1 2]
           :m {"a" 1} :s #{:pong [:ping 4]} :e [:note {:who "b" :n 5}]}])

(defn step
  "Both modules' `step`."
  [{:keys [n b r t l m s] :as st}]
  (assoc st :n (inc n) :b (not b) :r (update r :n inc) :t [(inc (first t)) (second t)]
            :l (conj l n) :m (assoc m "b" 2) :s (conj s [:ping n]) :e :pong))
