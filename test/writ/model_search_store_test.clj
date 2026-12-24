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

(defn- printed
  "x printed whole, as [its length, its hash]: a path's printed form runs to megabytes, and
  writ.hash's sha256 takes a second a megabyte."
  [x]
  (let [t (binding [*print-length* nil *print-level* nil] (pr-str x))]
    [(count t) (hash t)]))

(defn- shown
  "Graph g as the sha256 of its parts printed: every field but the code, each state, edge
  and state's moves, and the run and chain to each state."
  [g]
  (let [n (count (:states g))]
    (h/sha256 (pr-str [(printed (dissoc g :path :chain :code :states :edges :moves))
                       (mapv printed (:states g)) (mapv printed (:edges g)) (mapv printed (:moves g))
                       (mapv #(printed ((:path g) %)) (range n)) (mapv #(printed ((:chain g) %)) (range n))]))))

(def ^:private rounds-0-1
  "n4_f1's state constraint: every correct process in round 0 or 1."
  (fn [s x _] (or (not= 'system s) (every? #(<= (get-in x [:round %]) 1) (:corr t/n4-f1)))))

(def ^:private golden
  "[spec options `shown`], as main at 9adadf17 gives them, each spec's target loaded first
  (writ-c7d.167's fix of vars/refs-of)."
  [['writ.spec-demo.two-phase-mc-spec {} "78fdb9933a5f76f03f6668f36373e58b407387a00f0544e6e9c493b249743652"]
   ['writ.spec-demo.counter-mc-spec {:constraint (fn [s x _] (or (not= 'system s) (< x 5)))}
    "85aceb5b289450e61ae646f8397aec20010d5e8eef3631e2486b594634fcaab8"]
   ['writ.spec-demo.counter-mc-spec {:max-steps 3} "a0732cf3833bfc5b19ee612f86e7b4db4b65122a8c5e20b8cc38b6e25085e892"]
   ['writ.spec-demo.counter-mc-spec {:max-states 10} "a7072734366076d9b15267c53246dec6ff96204ac3266e75d06c92342f767855"]
   ['writ.spec-demo.counter-mc-bounded-spec {:goal #(= 2 (:value %))} "fec5d0ce0e7a0d6b12b990cb2a27107bcbd5e03550f5b3163923fe6681f21d1b"]
   ['writ.spec-demo.pair-split-mc-spec {} "13ba994fbb03d93daf06d92c9c87f9ffa14a66396b2c8e5d29c5bd7f7805a287"]
   ['writ.spec-demo.profile-page-mc-spec {} "e17d6e0d2237b8df6a4b2d53f110a5eda4092989eb88e189ae6a3863d91d28fd"]
   ['writ.spec-demo.split-tally-mc-spec {} "be4d082f8a02a1364d7d5062a321b6aa941de69cf16a138203d4c41b35cdb5d5"]
   ['writ.spec-demo.tip-jar-spec {} "2650fcbe75a992f34bc78e9fb1ce22ffbc336fb60d3dfec2ef490cca0b011ded"]
   ['writ.spec-demo.quint-semaphore-env-mc-spec {} "57909c14774db536098e6c0a377cc3572223b3a31d15382d802ba6c5bcf37b03"]
   ['writ.spec-demo.conj-end-spec {} "c2092a8b8c91f7c6388d52cc0b4e6b802026f2f9de923c81daa3fdf911d7c5c2"]
   ['writ.spec-demo.quint-tendermint-spec {:max-steps 7 :max-heartbeats 50000000}
    "55cda9a5e158f1e6e5dfd7719d8e74c8fd6f014411c32a53a14f16d91a071747"]
   ['writ.spec-demo.quint-tendermint-spec {:constraint rounds-0-1 :max-states 1500 :max-heartbeats 50000000}
    "1ab60a8db8ab85899ff1a9ec4a7af190323c5dd66c6d938b634d96079f4737e3"]])

(defn- load-target! [s] (require (:target (get @registry s))))

(deftest the-graph-is-the-same-as-before
  (doseq [[s o sha] golden]
    (load-target! s)
    (testing (str s " " (pr-str (dissoc o :constraint :goal)))
      (is (= sha (shown (ms/explore s o))))
      (testing "and the same from run to run"
        (is (= sha (shown (ms/explore s o))))))))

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
      (is (< per 6000) (str per " bytes a state, about 3900 alone in a process")))))
