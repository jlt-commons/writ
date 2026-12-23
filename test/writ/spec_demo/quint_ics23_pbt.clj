(ns writ.spec-demo.quint-ics23-pbt
  "quint's examples/cosmos/ics23/ics23.qnt (Apache-2.0, Copyright 2022 Informal Systems),
  module ics23pbt: a non-membership proof grown node by node.  The state is
  {:non-mem-proof {:key :left :right} :input-key word}, before Init has drawn {}."
  (:require [writ.spec-demo.quint-ics23 :as q]))

(def pbt-byte
  "ics23pbt's Byte: 0..3 and 32, for hash headers."
  (conj (set (range 4)) 32))

(defn to-word
  "toWord: map m's values in the order of its keys."
  [m]
  (mapv m (sort (keys m))))

(defn extend-proof
  "extend: the proof's path with one more node, of word: \"turnLeft\" puts it all in the
  prefix, else the prefix takes MaxPrefixLen of it and the suffix the next ChildSize."
  [proof dir word]
  (let [node (if (= "turnLeft" dir)
               {:prefix word :suffix []}
               {:prefix (q/slice word 0 q/max-prefix-len) :suffix (q/slice word q/max-prefix-len (+ q/max-prefix-len q/child-size))})]
    (update proof :path conj node)))

(defn- init [_] [:ready {}])
