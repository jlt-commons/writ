(ns writ.spec-demo.quint-ics23-pbt-spec
  "quint's examples/cosmos/ics23/ics23.qnt, module ics23pbt: Init draws two leaf proofs and
  a key to prove, each byte from Byte; each step draws the input key again and grows the
  left or the right proof by one node, of a word of five bytes.  The README's runs, up to
  10 steps, stop at the first state meeting MembershipVerified or NonMembershipVerified.
  Init's 5^8 choices and each step's 2 * 5^5 * 2 make the states too many to search, so
  the observations are reached by runs: chosen as quint's simulator chooses, and given."
  (:require [writ.spec :refer [spec graph on]]
            [writ.spec-demo.quint-ics23 :as q]
            [writ.spec-demo.quint-ics23-pbt :as p]
            [writ.spec.nondet :as nd]))

(spec writ.spec-demo.quint-ics23-pbt
  "Random ICS-23 proofs grown node by node."
  {:in {} :out {}})

(graph
  init  {:ready start}
  start {:init pbt}
  pbt   {:grow-left pbt, :grow-right pbt})

(defn- leaf-proof [k v p] {:key [k] :value [v] :leaf {:prefix [p]} :path []})

(def ^:private words
  "growLeft's and growRight's m: a map from 1..5 to Byte, its values the word."
  (nd/maps-of (nd/interval 1 (+ q/max-prefix-len q/child-size)) p/pbt-byte))

(on start
  {:init {:with {i p/pbt-byte lk p/pbt-byte lv p/pbt-byte lp p/pbt-byte rk p/pbt-byte rv p/pbt-byte rp p/pbt-byte
                 pk p/pbt-byte}
          :by   (fn [_ {:keys [i lk lv lp rk rv rp pk]}]
                  {:input-key [i]
                   :non-mem-proof {:key [pk] :left (leaf-proof lk lv lp) :right (leaf-proof rk rv rp)}})}})

;; Next: genKey, the input key drawn again, and growLeft or growRight
(on pbt {:with {i p/pbt-byte}}
  {:grow-left  {:with {dir #{"turnLeft" "turnRight"} m words}
                :by   (fn [s {:keys [i dir m]}]
                        (-> s (assoc :input-key [i]) (update-in [:non-mem-proof :left] p/extend-proof dir (p/to-word m))))}
   :grow-right {:with {dir #{"turnLeft" "turnRight"} m words}
                :by   (fn [s {:keys [i dir m]}]
                        (-> s (assoc :input-key [i]) (update-in [:non-mem-proof :right] p/extend-proof dir (p/to-word m))))}})

(defn membership-verified?
  "the observation MembershipVerified."
  [s]
  (let [l (get-in s [:non-mem-proof :left])]
    (boolean (and (seq s) (q/verify-membership? (q/exists-calculate l) l (:input-key s) (:value l))))))

(defn non-membership-verified?
  "the observation NonMembershipVerified."
  [s]
  (let [{:keys [left right] :as np} (:non-mem-proof s)
        k (:input-key s)]
    (boolean (and (seq s)
                  (not (q/less-than? k (:key left)))
                  (not (q/less-than? (:key right) k))
                  (q/verify-non-membership? (q/exists-calculate left) np k)))))
