(ns writ.quint-ics23-test
  "quint's examples/cosmos/ics23/ics23.qnt (Apache-2.0, Copyright 2022 Informal Systems)
  with its verdicts: module ics23test's unit tests, ics23pbt's two observations and the
  invariants of module trees, which quint's CI verifies with TLC."
  (:require [clojure.edn :as edn]
            [clojure.test :refer [deftest is testing]]
            [writ.run :as run]
            [writ.spec :as spec]
            [writ.spec-demo.quint-ics23 :as q]
            [writ.spec-demo.quint-ics23-pbt-spec :as pbt]
            [writ.spec-demo.quint-ics23-trees :as t]
            [writ.spec-demo.quint-ics23-trees-props :as props]
            [writ.spec.nondet :as nd]))

(defn- check [s] (spec/check s {:seed 1 :adequacy false :cache false :more-trials false}))

(defn- inv [r nm] (first (filter #(= nm (:invariant %)) (:invariants r))))

;; --- module ics23test --------------------------------------------------------------------

(deftest ics23test
  (testing "test1: existsCalculate"
    (is (= [32 0 4] (q/exists-calculate {:key [5] :value [5 6] :leaf {:prefix [5 6 7]}
                                         :path [{:prefix [5 6] :suffix [8]} {:prefix [5] :suffix [7]}]}))))
  (testing "test2..test4: isLeftMost"
    (is (q/left-most? [{:prefix [1] :suffix [3 4 5]} {:prefix [2] :suffix [3 4 5]} {:prefix [3] :suffix [3 4 5]}]))
    (is (q/left-most? [{:prefix [1 0 0 0] :suffix []} {:prefix [2] :suffix [3 4 5]} {:prefix [3] :suffix [3 4 5]}]))
    (is (q/left-most? [{:prefix [1] :suffix [3 4 5]} {:prefix [2 0 0 0] :suffix []} {:prefix [3] :suffix [3 4 5]}])))
  (testing "test5, test6: isRightMost"
    (is (q/right-most? [{:prefix [1 4 5 6] :suffix []} {:prefix [2 4 5 6] :suffix []} {:prefix [3 3 4 5] :suffix []}]))
    (is (q/right-most? [{:prefix [1 4 5 6] :suffix []} {:prefix [2] :suffix [0 0 0]} {:prefix [3 3 4 5] :suffix []}])))
  (testing "test7: isLeftStep"
    (is (q/left-step? {:prefix [1] :suffix [4 5 6]} {:prefix [2 7 8 9] :suffix []})))
  (testing "test8: isLeftNeighbor"
    (is (q/left-neighbor? [{:prefix [1] :suffix [4 5 6]} {:prefix [2 7 8 9] :suffix []}]
                          [{:prefix [1 4 5 6] :suffix []} {:prefix [2 7 8 9] :suffix []}])))
  (testing "test9: non-membership in the tree of leaves 2,3 and 4,5"
    (let [lhash (q/exists-calculate {:key [2] :value [3] :leaf {:prefix [0]} :path []})
          rhash (q/exists-calculate {:key [4] :value [5] :leaf {:prefix [0]} :path []})
          left {:key [2] :value [3] :leaf {:prefix [0]} :path [{:prefix [0] :suffix rhash}]}
          right {:key [4] :value [5] :leaf {:prefix [0]} :path [{:prefix (into [0] lhash) :suffix []}]}
          root [32 0 2]]
      (is (q/verify-non-membership? root {:key [1] :left q/nil-proof :right left} [1]))
      (is (not (q/verify-non-membership? root {:key [2] :left left :right right} [2])))
      (is (q/verify-non-membership? root {:key [3] :left left :right right} [3]))
      (is (not (q/verify-non-membership? root {:key [2] :left left :right right} [4])))
      (is (q/verify-non-membership? root {:key [5] :left right :right q/nil-proof} [5]))))
  (testing "a false law of each shape is refused"
    (is (not (q/left-most? [{:prefix [1 4 5 6] :suffix []} {:prefix [2] :suffix [3 4 5]}])))
    (is (not (q/right-most? [{:prefix [1] :suffix [3 4 5]}])))
    (is (not (q/left-step? {:prefix [2 7 8 9] :suffix []} {:prefix [1] :suffix [4 5 6]})))
    (is (not (q/less-than? [5 6] [5])))))

;; --- module ics23pbt ---------------------------------------------------------------------

(defn- run-states
  "The values of a run of ics23pbt, init and up to 10 steps as `quint run --max-steps=10`
  takes, the environment's moves given by env (writ.run's :env)."
  [env seed]
  (let [tr (atom nil)]
    (try (run/run 'writ.spec-demo.quint-ics23-pbt {} {} {:depth 13 :env env :seed seed :record #(reset! tr %)})
         (catch Exception _ nil))
    (vec (keep #(when (and (= :step (:kind %)) (= 'pbt (:step %)) (seq (:value %))) (:value %)) (:states @tr)))))

(defn- script [moves]
  (let [i (atom -1)] (fn [_] (get moves (swap! i inc)))))

(def ^:private zeros {1 0 2 0 3 0 4 0 5 0})

(defn- non-member-moves
  "Leaves 0 and 2, then the left grown by a node turning right and the right by one turning
  left, of word w: 1 is proved absent when both roots agree, sum(w) = 6 modulo 8."
  [w]
  [[:init {:i 1 :lk 0 :lv 0 :lp 0 :rk 2 :rv 0 :rp 0 :pk 1}]
   [:grow-left {:i 1 :dir "turnRight" :m zeros}]
   [:grow-right {:i 1 :dir "turnLeft" :m w}]])

(deftest ics23pbt
  (testing "MembershipVerified: a run chosen as quint's simulator chooses reaches it"
    (let [vs (run-states :simulate 1)]
      (is (= 11 (count vs)) "Init and 10 steps")
      (is (some pbt/membership-verified? vs))))
  (testing "NonMembershipVerified: a run chosen as quint's simulator chooses reaches it: seed 145, the
            145th run sampled from seed 1 (quint samples up to 10000)"
    (is (some pbt/non-membership-verified? (run-states :simulate 145))))
  (testing "NonMembershipVerified, by a run given: the roots agree at 2"
    (let [vs (run-states (script (non-member-moves {1 3 2 3 3 0 4 0 5 0})) 1)]
      (is (= 3 (count vs)) "each move taken")
      (is (not-any? pbt/non-membership-verified? (butlast vs)))
      (is (pbt/non-membership-verified? (last vs)))
      (is (= [32 0 2] (q/exists-calculate (get-in (last vs) [:non-mem-proof :right]))))))
  (testing "a false one of the same shape is refused: the roots differ"
    (let [vs (run-states (script (non-member-moves {1 3 2 2 3 0 4 0 5 0})) 1)]
      (is (= 3 (count vs)))
      (is (not-any? pbt/non-membership-verified? vs)))))

;; --- the model check's parameter sets and budget ---------------------------------------

(deftest model-check-max-values
  (testing "past 100 values a parameter's set leaves the search open"
    (let [r (check 'writ.spec-demo.quint-ics23-cap-spec)]
      (is (= :open (get-in r [:model-check :termination :kind])))
      (is (re-find #"729 values, more than 100" (get-in r [:model-check :termination :why])))
      (is (= :inconclusive (:verdict (inv r 'small))))))
  (testing ":max-values 729 takes each, and the map breaking `small` is found"
    (let [r (check 'writ.spec-demo.quint-ics23-cap-wide-spec)
          i (inv r 'small)]
      (is (= :violated (:verdict i)))
      (is (some #{8} (vals (:m (:value (last (:states (:trace i))))))))))
  (testing "a work budget too small is the spec's to raise"
    (let [r (check 'writ.spec-demo.quint-ics23-cap-starved-spec)]
      (is (= :open (get-in r [:model-check :termination :kind])))
      (is (re-find #"`model-check` \{:max-heartbeats n\} raises it" (get-in r [:model-check :termination :why])))))
  (testing "neither takes a count that is no positive integer"
    (doseq [o [{:max-values 0} {:max-heartbeats -1} {:max-values 1.5}]]
      (is (thrown-with-msg? Exception #"as a positive integer" (eval (list 'writ.spec/model-check o)))))))

;; --- module trees ------------------------------------------------------------------------

(def ^:private every-tree
  "Init's trees, drawn as the spec draws them: every set of nodes from 2..7 with leaves,
  each valuing of them."
  (delay (distinct (for [idx (nd/items (nd/powerset (nd/interval 2 7)))
                         :let [ls (t/leaf-keys idx)] :when (seq ls)
                         vs (nd/items (nd/maps-of ls t/tree-byte))]
                     (t/init-tree idx vs)))))

(deftest tree-states
  (testing "Init makes 11880 trees; with their keys they are TLC's 1331640 states"
    (is (= 11880 (count @every-tree)))
    (is (= 1331640 (reduce + (for [s @every-tree :let [n (count (get-in s [:tree :leafs]))]]
                               (* n n (count t/tree-byte)))))))
  (testing "isTree, which the .qnt defines and checks nowhere, holds of each"
    (is (every? #(t/tree? (:tree %)) @every-tree))
    (is (not (t/tree? {:leafs {2 {:key [3] :value [0]} 3 {:key [2] :value [0]}} :left {1 2} :right {1 3}}))
        "nor of one whose leaves' keys are out of order")))

(deftest trees
  (let [r (check 'writ.spec-demo.quint-ics23-trees-spec)
        mc (:model-check r)]
    (is (not (re-find #"(?m)^law .* fails" (:message r))) (:message r))
    (testing "every tree Init makes is searched, the two states before Init and the 24 leaf
              sets between its draws"
      (is (= 11906 (:states mc)))
      (is (= :explored-all-reachable-states (get-in mc [:termination :kind])) (pr-str (:termination mc))))
    (testing "MemInv and NonMemInv hold in every state, as TLC finds"
      (is (= :proved (:verdict (inv r 'mem))))
      (is (= :proved (:verdict (inv r 'non-mem)))))
))

(deftest tree-proof
  (testing "TreeProofInv is violated: leaves 3 and 4 of the tree 1 -> (2 -> 4), 3 calculate
            different roots, 4's path taking node 2's hash for node 3's"
    (let [r (check 'writ.spec-demo.quint-ics23-tree-proof-spec)
          i (inv r 'tree-proof)
          t (:trace i)
          end (:value (last (:states t)))]
      (is (= :violated (:verdict i)))
      (is (= t (edn/read-string (pr-str t))) "the trace is EDN")
      (is (= {:leafs {3 {:key [3] :value [0]} 4 {:key [4] :value [0]}} :left {1 2, 2 4} :right {1 3}}
             (:tree end)))
      (is (not (props/tree-proof-inv? (props/view end) 3 4)))
      (is (props/tree-proof-inv? (props/view end) 3 3)))))
