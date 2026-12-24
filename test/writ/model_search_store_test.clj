(ns writ.model-search-store-test
  "writ-c7d.167: what a model search keeps per state.  Each state is stored once, under
  the key the search first gave it, and the graph explore returns holds none of the
  search's own store; the graph itself (states, ids, edges, moves, runs and chains) is the
  same, byte for byte, as before the store changed."
  (:require [clojure.test :refer [deftest is testing]]
            [jolt.scheme :as scheme]
            [writ.hash :as h]
            [writ.spec.model-search :as ms]
            [writ.spec.state-search :as ss]
            [writ.spec.surface :refer [registry]]
            [writ.spec.vars :as vars]
            [writ.spec-demo.quint-tendermint :as t]
            [writ.spec-demo.two-phase-mc-spec]
            [writ.spec-demo.counter-mc-spec]
            [writ.spec-demo.counter-mc-bounded-spec]
            [writ.spec-demo.pair-split-mc-spec]
            [writ.spec-demo.profile-page-mc-spec]
            [writ.spec-demo.split-tally-mc-spec]
            [writ.spec-demo.tip-jar-spec]
            [writ.spec-demo.quint-semaphore-env-mc-spec]
            [writ.spec-demo.conj-end-spec]
            [writ.spec-demo.quint-tendermint-spec]
            [writ.spec-demo.lazy-vars-mc-spec]))

(defn- shown
  "Graph g as text: every field but the code, and the run and chain to each state."
  [g]
  (let [n (count (:states g))]
    (pr-str [(dissoc g :path :chain :code) (mapv (:path g) (range n)) (mapv (:chain g) (range n))])))

(def ^:private rounds-0-1
  "n4_f1's state constraint: every correct process in round 0 or 1."
  (fn [s x _] (or (not= 'system s) (every? #(<= (get-in x [:round %]) 1) (:corr t/n4-f1)))))

(def ^:private golden
  "[spec options sha256 of `shown`], the sha256s of main at 9adadf17 (each spec's target
  loaded first, writ-c7d.167's fix of vars/refs-of)."
  [['writ.spec-demo.two-phase-mc-spec {} "dbe3285e3813f59aab05e0758d7d0f9f7da42826eeb407cd036485476a8ccf52"]
   ['writ.spec-demo.counter-mc-spec {:constraint (fn [s x _] (or (not= 'system s) (< x 5)))}
    "137ac73c76161a823524398c8d65870567bf68d6bc270f3079d7f1abd42c6c62"]
   ['writ.spec-demo.counter-mc-spec {:max-steps 3} "bbe608ea0f251a18ccd762a4455727642d1b522e04d4ca80503d3dbc07dea2db"]
   ['writ.spec-demo.counter-mc-spec {:max-states 10} "ec7cd5d5393aa884df93f73f3a956ac4503c68290c518893b7237f5d81e04968"]
   ['writ.spec-demo.counter-mc-bounded-spec {:goal #(= 2 (:value %))} "cc2eaf2ca61093a36368caed19663a90781399b1afb6af2c8eed41923eeba90d"]
   ['writ.spec-demo.pair-split-mc-spec {} "7a9cf4a52c73a358f0151260bd04b37754172a7349f3a1a38975633bde92212f"]
   ['writ.spec-demo.profile-page-mc-spec {} "a25600b253dddaa535e0f6e200d9052c7ce1a07dab0538f7c27b5fb73b28b6e5"]
   ['writ.spec-demo.split-tally-mc-spec {} "03041916b1560a9b6f6134d8c25195771603202f9c2c3245a763189bdc4df22a"]
   ['writ.spec-demo.tip-jar-spec {} "6bc9508d33c47b082b2cce7322b59adf28551e409381d840afbed02982962752"]
   ['writ.spec-demo.quint-semaphore-env-mc-spec {} "11aed5af9a82d0cafa352bc9bd447f7c8eb8c3f749614bc700ac2e16d631b4a7"]
   ['writ.spec-demo.conj-end-spec {} "c9e061d72cf38ea5511c192d20cb6b256aad4a9f2613f262325cb7a715b69077"]
   ['writ.spec-demo.quint-tendermint-spec {:max-steps 7 :max-heartbeats 50000000}
    "3832125716c3cc65cdd320283e9b5fc80a2c0fb795672a89097b0335ca5ef12e"]
   ['writ.spec-demo.quint-tendermint-spec {:constraint rounds-0-1 :max-states 3000 :max-heartbeats 50000000}
    "b89d1957c5034f889e3c231e9d18a18f42c551502f7769790fccda138539491c"]])

(defn- load-target! [s] (require (:target (get @registry s))))

(deftest the-graph-is-the-same-as-before
  (doseq [[s o sha] golden]
    (load-target! s)
    (testing (str s " " (pr-str (dissoc o :constraint :goal)))
      (is (= sha (h/sha256 (shown (ms/explore s o)))))
      (testing "and the same from run to run"
        (is (= sha (h/sha256 (shown (ms/explore s o)))))))))

(deftest a-target-not-yet-loaded-has-its-vars
  (testing "the spec namespace does not require its target; the vars are found once the
            search has loaded it, so the step's count is in the state after it"
    (let [e (get @registry 'writ.spec-demo.lazy-vars-mc-spec)]
      (when-not (find-ns (:target e))
        (is (= 1 (count (vars/refs-of e)))))
      (let [g (ms/explore 'writ.spec-demo.lazy-vars-mc-spec {})]
        (is (= #{{:hits 0} {:hits 1}} (set (map :vars (:states g)))))
        (is (= [{:hits 1}] (distinct (map :vars (filter #(keyword? (:step %)) (:states g))))))))))

(deftest a-state-is-stored-once
  (let [r (ss/search {:entry 'a :x 0 :wait? (constantly false) :graph? true :all-moves? true :keyed-moves? true
                      :key (fn [x] (ms/state-key x))
                      :moves (fn [_ x] (if (< x 3) [{:ps [{:v (inc x)}] :to ['a (inc x)]} {:ps [{:v 0}] :to ['a 0]}] []))})
        {:keys [nodes moves]} (:graph r)
        stored (fn [k] (key (find nodes k)))]
    (testing "every move refers to its state by the key it was stored under, not a copy"
      (is (= 4 (count nodes)))
      (is (every? (fn [[_ ms]] (every? #(identical? (:key %) (stored (:key %))) ms)) moves)))
    (testing "and a move holds its positions and that key, not the state it reached"
      (is (every? (fn [[_ ms]] (every? #(= #{:ps :key} (set (keys %))) ms)) moves)))))

(deftest the-key-scope-keeps-the-stored-states'-collections
  (testing "a search's key scope keeps the keys of the collections of states it stored, not
            of every successor it keyed and found seen (those would be kept from the collector
            until the scope ends)"
    (let [shared (set (range 20))
          a {:msgs shared :step 0}
          seen-again {:msgs shared :step 1}]
      (ms/with-state-keys
        (fn []
          (ms/staging-keys
            (fn []
              (let [ka (ms/state-key a)]
                (ms/state-key seen-again)
                (ms/keep-keys! a)
                (ms/drop-staged-keys!)
                (is (= #{a shared} (ms/kept-key-colls)) "a and its set, not seen-again")
                (is (identical? ka (ms/state-key a)))
                (testing "and a key staged is the key state-key gives"
                  (is (= (ms/state-key {:msgs (set (range 20)) :step 1}) (ms/state-key seen-again))))))))))))

(defn- random-key
  "A random tree in the shape of a state key: vectors of numbers, keywords, symbols,
  strings, nil, booleans and characters, often a prefix of one another as printed (1 and
  10, :a and :ab, [1] and [1 2])."
  [^java.util.Random rnd depth]
  (let [leaves [1 10 12 2 -1 0 100 :a :ab :b 'a 'ab "a" "ab" "a b" "" nil true false \a "p1" "p10"]]
    (if (or (zero? depth) (< (.nextInt rnd 10) 3))
      (nth leaves (.nextInt rnd (count leaves)))
      (vec (repeatedly (.nextInt rnd 4) #(random-key rnd (dec depth)))))))

(deftest keys-sort-as-their-printed-forms
  (testing "graph-of orders a layer by the keys' printed forms without printing them whole:
            the order is the one sort-by pr-str gives"
    (let [rnd (java.util.Random. 167)
          ks (vec (repeatedly 3000 #(random-key rnd 4)))
          sign #(Integer/signum (int %))]
      (doseq [[a b] (partition 2 ks)]
        (is (= (sign (compare (pr-str a) (pr-str b))) (sign (ms/printed-compare a b))) (pr-str [a b])))
      (is (= (sort-by pr-str ks) (sort ms/printed-compare ks))))))

(defn- live-bytes
  "The bytes in use after full collections."
  []
  (loop [i 0]
    (let [b (try (scheme/eval-string "(begin (collect (collect-maximum-generation)) (collect (collect-maximum-generation)) (bytes-allocated))")
                 ;; another thread running: try again shortly
                 (catch Throwable t (when (> i 50) (throw t))))]
      (or b (do (Thread/sleep 100) (recur (inc i)))))))

(def ^:private kept (atom nil))

(deftest the-bytes-a-graph-keeps-per-state
  (testing "n4_f1 Tendermint, rounds 0 and 1, its first 5000 states: the graph explore returns holds its states, edges
            and moves, not the search's store (about 11 KB a state before writ-c7d.167)"
    (let [before (live-bytes)
          _ (reset! kept (ms/explore 'writ.spec-demo.quint-tendermint-spec {:constraint rounds-0-1 :max-states 5000 :max-heartbeats 50000000}))
          n (count (:states @kept))
          per (quot (- (live-bytes) before) n)]
      (reset! kept nil)
      (is (= 5001 n))
      (is (< per 4000) (str per " bytes a state")))))
