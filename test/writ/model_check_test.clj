(ns writ.model-check-test
  "`model-check`: a behaviour spec's invariants checked in every state its runs reach, a
  violation as a replayed trace, a full search certified by the reachable set."
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec.model-check :as mc]
            [writ.spec.model-search :as ms]
            [writ.spec.model-states :as ss]
            [writ.spec.behaviour :as bh]
            [writ.spec.behaviour-induction :as ind]
            [writ.spec-demo.two-phase-bug-mc-spec]
            [writ.spec-demo.counter-mc-spec]
            [writ.spec-demo.counter-mc-bounded-spec]
            [writ.spec-demo.counter-mc-wide-spec]
            [writ.spec-demo.quint-lock-mc-spec]
            [writ.spec-demo.profile-page-mc-spec]
            [writ.spec-demo.split-tally-mc-spec]
            [writ.spec-demo.split-tally-odd-spec]
            [writ.spec-demo.mirror-mc-spec]
            [writ.spec-demo.crossing-mc-spec]
            [writ.spec-demo.crossing-loose-spec]
            [writ.spec-demo.pair-bump-mc-spec]
            [writ.spec-demo.pair-bump-odd-spec]
            [writ.spec-demo.pair-split-mc-spec]
            [writ.spec-demo.crossing-tally-mc-spec]
            [writ.spec-demo.pair-ack-mc-spec]))

(defn- check [spec-ns & [opts]] (spec/check spec-ns (merge {:seed 1 :adequacy false} opts)))

(defn- inv [r] (first (:invariants r)))

(deftest a-reachable-violation-is-a-replayed-trace
  (let [r (check 'writ.spec-demo.two-phase-bug-mc-spec)
        {:keys [verdict trace]} (inv r)]
    (is (= :violated verdict))
    (is (not (:ok r)))
    (testing "a shortest run: a commit and an abort, as Veil's two_phase_commit_bug.out"
      ;; which of the two comes first is the search's order of moves (the `on` declares
      ;; :abort before :commit); it was the hash order of the states' keys, which put the
      ;; commit first as Veil's run has it
      (let [[ready & moves] (keep :outcome (:states trace))]
        (is (= :ready ready))
        (is (= #{:commit :abort} (set moves)))
        (is (= 2 (count moves))))
      (is (true? (get-in trace [:meta :replayed]))))
    (is (= :found (get-in r [:model-check :termination :kind])))))

(deftest a-state-constraint-leaves-it-inconclusive
  (let [r (check 'writ.spec-demo.counter-mc-spec)]
    (is (= :inconclusive (:verdict (inv r))))
    (is (= :state-constraint (:bound (inv r))))
    (is (= 6 (get-in r [:model-check :states])))
    (is (:ok r))))

(deftest the-reachable-set-is-a-certificate-the-kernel-checks
  (let [r (check 'writ.spec-demo.counter-mc-bounded-spec {:kernel {}})
        s (inv r)]
    (is (:ok r))
    (testing "every law of the certificate decided by evaluation, and checked by the kernel"
      (is (every? #(contains? #{:proved :evaluated} (:status %)) (:laws s)))
      (is (every? #(= :kernel-checked (:kernel %)) (:laws s))))
    (testing "the events drive it and its init step's law is kernel-checked: proved, of its model
              (writ-c7d.27)"
      (is (= :proved (:verdict s)))
      (is (re-find #"environment-driven system" (:text s))))
    (is (= :kernel-checked (get-in s [:kernel :status])))
    (testing "a law decided on particular values is not called tested"
      (is (not (re-find #"only tested them \([^)]*\): [^\n]*#model" (:message r)))))))

(deftest a-constant-init-step-is-proved-without-the-kernel
  ;; init returns [:ready 0]: the prover reads the literal as a vector (writ-c7d.40)
  (let [r (check 'writ.spec-demo.counter-mc-bounded-spec {:cache false})
        s (inv r)]
    (is (= :proved (:status (first (filter #(= 'counter-mc:init (:law %)) (:laws r))))))
    (is (= :proved (:verdict s)) (:text s))
    (is (empty? (:capped s)))))

;; the certificate of the bounded counter with R in blocks of `chunk` states
(defn- counter-certificate [chunk]
  (let [sn 'writ.spec-demo.counter-mc-bounded-spec
        e (:e (ms/machine sn))
        e (update e :behaviour-model-checks (fn [cs] (conj (vec (butlast cs)) (assoc (last cs) :chunk chunk))))
        g (mc/search sn e)]
    (mc/certificate (assoc (bh/law-ctx e) :spec-ns sn) (first (ind/invariants e)) g)))

(deftest every-law-reads-one-shared-r-and-covers-its-block
  (let [c (counter-certificate 2)
        {:keys [nb laws]} (first (filter :nb (:transitions c)))
        ;; R, which the obligation counts: the hints' var aside
        refs (fn [law] (set (map second (re-seq #"\(clojure.core/count (writ\.spec\.model-states\.r/r[0-9a-f]+)\)"
                                               (pr-str (:defs law))))))]
    (testing "R in blocks: a law per block, each a call (o nb i) of the transition's one obligation fn"
      (is (< 1 nb))
      (is (= (range nb) (map :block laws)))
      (is (= 1 (count (set (map (comp first :prop) laws)))))
      (is (= (for [i (range nb)] [nb i]) (map (comp rest :prop) laws)))
      (testing "which says R has n blocks"
        (is (re-find #"\(clojure.core/= n__m \(clojure.core/count " (pr-str (:defs (first laws)))))))
    (testing "the laws name one var for R"
      (is (= 1 (count (into #{} (mapcat refs) laws)))))
    (is (empty? (mc/coverage-problems c)))
    (testing "a block left without its law, or with two, is a coverage problem"
      (let [drop1 (update-in c [:transitions] (fn [ts] (mapv #(if (:nb %) (update % :laws (comp vec rest)) %) ts)))
            twice (update-in c [:transitions] (fn [ts] (mapv #(if (:nb %) (update % :laws (fn [ls] (conj ls (first ls)))) %) ts)))]
        (is (seq (mc/coverage-problems drop1)))
        (is (seq (mc/coverage-problems twice)))))))

(deftest r-is-named-by-its-contents
  ;; a bundle's verify states the laws again in a process that interned other values first
  (let [v [[1 2] [3]]]
    (is (= (ss/shared v) (ss/shared (mapv (comp vec seq) v)) (ss/shared-by-value [[1 2] [3]])))
    (is (not= (ss/shared v) (ss/shared [[1 2] [4]])))
    (is (= v @(resolve (ss/shared v))))
    (testing "the law names its R so, whatever was interned before"
      (ss/shared [[:other]])
      (let [refs #(set (re-seq #"writ\.spec\.model-states\.r/r[0-9a-f]+" (pr-str (map :defs (mapcat :laws (:transitions %))))))]
        (is (= (refs (counter-certificate 2)) (refs (counter-certificate 2))))))))

(defn- wide-certificate []
  (let [sn 'writ.spec-demo.counter-mc-wide-spec
        e (:e (ms/machine sn))]
    (mc/certificate (assoc (bh/law-ctx e) :spec-ns sn) (first (ind/invariants e)) (mc/search sn e))))

(deftest a-wide-transition's-witness-is-a-set-made-once-per-state
  ;; writ-c7d.149: a state with n successors looks each one up in a set of its hinted states,
  ;; bound once for the state, where it scanned the hints for each; a narrow one keeps the
  ;; scan, which the kernel reduces faster
  (let [defs #(pr-str (mapcat :defs (mapcat :laws (:transitions %))))
        set? #(boolean (re-find #"\(clojure.core/contains\? ws__m " %))
        scan? #(boolean (re-find #"clojure.core/some \(clojure.core/fn \[\[b__m k__m\]\]" %))
        wide (defs (wide-certificate))
        narrow (defs (counter-certificate 2))]
    (is (re-find #"\(clojure.core/let \[ws__m \(clojure.core/into #\{\} \(clojure.core/map \(clojure.core/fn \[\[b__m k__m\]\]" wide))
    (is (= [true false] [(set? wide) (scan? wide)]))
    (is (= [false true] [(set? narrow) (scan? narrow)]))
    (testing "its laws hold, and the invariant is proved"
      (let [s (inv (check 'writ.spec-demo.counter-mc-wide-spec))]
        (is (= :proved (:verdict s)) (:text s))))
    (testing "R without a state a jump reaches: the law fails"
      (let [sn 'writ.spec-demo.counter-mc-wide-spec
            g (mc/search sn (:e (ms/machine sn)))
            cut (update g :states (fn [ss] (vec (remove #(and (= 'system (:step %)) (= 7 (:value %))) ss))))]
        (with-redefs [mc/search (fn [_ _] cut)]
          (let [s (inv (check sn))]
            (is (= :unproved (:verdict s)))
            (is (re-find #"not closed" (str (:why s))))))))))

(defn with-chunk
  "(f) with the bounded counter's model check in blocks of chunk states."
  [chunk f]
  (let [sn 'writ.spec-demo.counter-mc-bounded-spec
        e (get @spec/registry sn)]
    (try (swap! spec/registry update-in [sn :behaviour-model-checks]
                (fn [cs] (conj (vec (butlast cs)) (assoc (last cs) :chunk chunk))))
         (f)
         (finally (swap! spec/registry assoc sn e)))))

(deftest the-kernel-discharges-each-obligation-by-its-laws
  ;; writ-c7d.31: the kernel's certificate G.mc takes each obligation of the system from
  ;; the laws' own theorems, a transition's blocks as forall i < n
  (with-chunk 2
    #(let [r (check 'writ.spec-demo.counter-mc-bounded-spec {:kernel {}})
           {:keys [kernel] :as s} (inv r)]
       (is (= :proved (:verdict s)))
       (is (= :kernel-checked (:status kernel)) (pr-str kernel))
       (is (re-find #"\.mc$" (str (:certificate kernel))))
       (is (re-find #"discharged by the certificate's laws" (:text s)))
       (testing "the block laws call one fn each transition"
         (is (= 4 (count (filter #(re-find #"system:(step|reset)\.\d" (str (:law %))) (:laws s)))))))))

(deftest a-certificate-that-is-not-closed-fails
  (let [g (mc/search 'writ.spec-demo.counter-mc-bounded-spec
                     (:e (ms/machine 'writ.spec-demo.counter-mc-bounded-spec)))
        ;; R without the state 2: the step from 1 leaves it
        cut (update g :states (fn [ss] (vec (remove #(and (= 'system (:step %)) (= 2 (:value %))) ss))))]
    (with-redefs [mc/search (fn [_ _] cut)]
      (let [r (check 'writ.spec-demo.counter-mc-bounded-spec)]
        (is (= :unproved (:verdict (inv r))))
        (is (re-find #"not closed" (:why (inv r))))
        (is (not (:ok r)))))))

(deftest a-certificate-law-that-throws-is-undecided-not-open
  (let [g (mc/search 'writ.spec-demo.counter-mc-bounded-spec
                     (:e (ms/machine 'writ.spec-demo.counter-mc-bounded-spec)))
        ;; a state the guards cannot compare: the law throws on it
        odd (update g :states conj {:id (count (:states g)) :step 'system :value "a" :vars nil :depth 1})]
    (with-redefs [mc/search (fn [_ _] odd)]
      (let [{:keys [verdict why]} (inv (check 'writ.spec-demo.counter-mc-bounded-spec))]
        (is (= :unproved verdict))
        (is (re-find #"is not decided: it throws" why))
        (is (not (re-find #"not closed" why)))))))

(deftest the-form-checks-its-options
  (is (thrown-with-msg? Exception #"unknown options"
                        (eval '(writ.spec/model-check {:depth 3}))))
  (is (thrown-with-msg? Exception #":max-steps as a positive integer"
                        (eval '(writ.spec/model-check {:max-steps 0}))))
  (is (thrown-with-msg? Exception #":constraint"
                        (eval '(writ.spec/model-check {:constraint 3})))))

(deftest an-invariant-that-is-not-inductive-holds-of-the-reachable-set
  (let [r (check 'writ.spec-demo.quint-lock-mc-spec)
        s (inv r)]
    (is (:ok r))
    (is (= 28 (get-in r [:model-check :states])))
    (testing "R is closed, but only the runs from :inputs were searched"
      (is (= :tested (:verdict s)))
      (is (some #(re-find #"started from the :inputs given" %) (:capped s))))
    (testing "the first state's membership is one-sided by design, and not reported"
      (is (not (re-find #"model:mutex:init`: " (:message r)))))))

(deftest a-check-keeps-no-search-once-it-returns
  ;; a bench checks hundreds of specs in one process: a graph kept per spec adds up
  (let [held #(count @@#'mc/searched)
        before (held)]
    (check 'writ.spec-demo.counter-mc-spec)
    (is (= before (held)))))

;; --- forks, joins and nested specs (writ-c7d.28) ---------------------------------------------

(deftest a-fork-is-searched-over-every-interleaving
  (let [g (ms/explore 'writ.spec-demo.profile-page-mc-spec {})
        par (filter :par (:states g))]
    (is (= :explored-all-reachable-states (get-in g [:termination :kind])))
    (testing "the branches' states together, each branch moving in turn"
      (is (seq par))
      (is (= #{'fetch-user 'fetch-orders 'fetch-user&fetch-orders} (set (map :step par)))))
    (testing "both orders of the branches reach the join, and the page is rendered"
      (is (some #(= 'render (:step %)) (:states g)))
      (is (some #(= {:name "Ada" :count 1} (:value %)) (filter #(= :done (:step %)) (:states g)))))))

(deftest a-fork-and-its-join-are-certified
  (let [r (check 'writ.spec-demo.profile-page-mc-spec {:kernel {}})
        s (inv r)]
    (is (:ok r))
    (is (= :proved (:verdict s)) (:text s))
    (testing "an invariant of every step is not asked of a branch waiting at the join"
      (is (= :proved (:verdict (second (:invariants r)))) (:text (second (:invariants r)))))
    (testing "the fork's transitions and the join's have laws, none unstated"
      (let [names (set (map (comp str :law) (:laws s)))]
        (is (contains? names "profile-page#model:checked:start:ok->fetch-user"))
        (is (contains? names "profile-page#model:checked:fetch-user&fetch-orders:ok"))))))

(deftest a-fork-past-the-first-step-is-kernel-checked
  (let [r (check 'writ.spec-demo.split-tally-mc-spec {:kernel {}})
        s (inv r)]
    (is (:ok r))
    (is (= :proved (:verdict s)) (:text s))
    (testing "a law per block of R at the fork's step, for the join too"
      (is (some #(= "split-tally#model:ordered:less&count-up:ok" (str (:law %))) (:laws s))))
    (is (= :kernel-checked (get-in s [:kernel :status])) (:text s))))

(deftest a-state-inside-a-fork-that-breaks-it-is-a-replayed-trace
  (let [r (check 'writ.spec-demo.split-tally-odd-spec)
        {:keys [verdict trace]} (inv r)]
    (is (= :violated verdict))
    (is (not (:ok r)))
    (is (true? (get-in trace [:meta :replayed])))
    (testing "the run enters both branches, then breaks it at less"
      (is (= 'less (get-in trace [:meta :breaks :step])))
      (is (some #(= 'count-up (:step %)) (:states trace))))))

(deftest a-race-goes-on-from-each-winner
  (let [r (check 'writ.spec-demo.mirror-mc-spec)
        s (inv r)]
    (is (:ok r))
    (is (= :proved (:verdict s)) (:text s))))

(deftest a-nested-spec-is-searched-through-its-interface
  (let [r (check 'writ.spec-demo.crossing-mc-spec)
        s (inv r)]
    (is (:ok r))
    (is (= :proved (:verdict s)) (:text s))
    (testing "every lane the light's :out allows on green is a state at go"
      (let [g (mc/search 'writ.spec-demo.crossing-mc-spec (:e (ms/machine 'writ.spec-demo.crossing-mc-spec)))]
        (is (= #{{:lane 1} {:lane 2}} (set (map :value (filter #(= 'go (:step %)) (:states g))))))))
    (testing "its transition rests on the nested spec's check"
      (is (some #(= 'writ.spec-demo.walk-light (:target %)) (:interfaces r))
          (pr-str (:interfaces r))))))

(deftest a-breach-only-the-interface-allows-is-not-a-violation
  (let [s (inv (check 'writ.spec-demo.crossing-loose-spec))]
    (is (= :unproved (:verdict s)))
    (is (re-find #"not on a run of the code" (:why s)))))

;; --- forks whose branches update the vars (writ-c7d.14, writ-c7d.83) ------------------------

(deftest a-fork-whose-branches-share-a-var-is-certified-over-its-interleavings
  (let [r (check 'writ.spec-demo.pair-bump-mc-spec {:kernel {}})
        s (inv r)]
    (is (:ok r) (:message r))
    (is (= :proved (:verdict s)) (:text s))
    (is (= :kernel-checked (get-in s [:kernel :status])) (:text s))
    (testing "a law per branch move from each position where both branches are"
      (is (some #(= "pair-bump#model:settled:start:ok_bump-again+twice_1.twice:ok" (str (:law %))) (:laws s))))
    (testing "every order of the steps is searched: doubling first, between and last"
      (let [g (mc/search 'writ.spec-demo.pair-bump-mc-spec (:e (ms/machine 'writ.spec-demo.pair-bump-mc-spec)))]
        (is (= #{2 3 4} (set (map #(get-in % [:vars :total]) (filter #(= 'settle (:step %)) (:states g))))))))))

(deftest an-order-of-the-branches-that-breaks-it-is-a-replayed-trace
  (let [{:keys [verdict trace]} (inv (check 'writ.spec-demo.pair-bump-odd-spec))]
    (is (= :violated verdict))
    (is (true? (get-in trace [:meta :replayed])))
    (is (= 'settle (get-in trace [:meta :breaks :step])))
    (is (not= 4 (get-in trace [:meta :breaks :vars :total])))))

(deftest a-branch-waiting-at-its-step-sees-the-other-branch's-updates
  ;; the branches do not interfere (neither reads what the other updates), but an
  ;; invariant at right-again reads `a`, which left may update before it is reached
  (let [r (check 'writ.spec-demo.pair-split-mc-spec)
        [counted untouched] (:invariants r)]
    (is (= :violated (:verdict untouched)))
    (is (= 'right-again (get-in untouched [:trace :meta :breaks :step])))
    (is (= 1 (get-in untouched [:trace :meta :breaks :vars :a])))
    (is (not= :proved (:verdict counted)))))

;; --- a nested spec in a spec with vars (writ-c7d.12) -----------------------------------------

(deftest a-nested-spec-that-touches-none-of-the-vars-keeps-them
  (let [r (check 'writ.spec-demo.crossing-tally-mc-spec {:kernel {}})
        s (inv r)]
    (is (:ok r) (:message r))
    (is (= :proved (:verdict s)) (:text s))
    (is (= :kernel-checked (get-in s [:kernel :status])) (:text s))
    (testing "across the light the tally is as it was; go counts the walker"
      (let [g (mc/search 'writ.spec-demo.crossing-tally-mc-spec (:e (ms/machine 'writ.spec-demo.crossing-tally-mc-spec)))]
        (is (= #{{:crossed 0}} (set (map :vars (filter #(= 'go (:step %)) (:states g))))))
        (is (= #{{:crossed 1}} (set (map :vars (filter #(= :crossed (:step %)) (:states g))))))))))

;; --- an event at a step of a fork's branch (writ-c7d.83) ------------------------------------

(deftest an-event-at-a-branch's-step-interleaves-with-the-other-branch
  (let [r (check 'writ.spec-demo.pair-ack-mc-spec)
        s (inv r)
        g (mc/search 'writ.spec-demo.pair-ack-mc-spec (:e (ms/machine 'writ.spec-demo.pair-ack-mc-spec)))]
    (is (:ok r) (:message r))
    (is (= :explored-all-reachable-states (get-in g [:termination :kind])))
    (testing "compute runs before the acknowledgement and after it"
      (is (= #{{:acks 0} {:acks 1}} (set (map :vars (filter #(some (fn [b] (= 'compute (:step b))) (get-in % [:par :bs])) (:states g))))))
      (is (some #(= {:step 'waiting :event :ack :env true} (:label %)) (:edges g))))
    (testing "the certificate states the event as a move of its branch, and its laws hold"
      (is (some #(re-find #"waiting\+compute_\d\.waiting:ack" (str (:law %))) (:laws s)))
      (is (every? #(contains? #{:proved :evaluated :tested} (:status %)) (:laws s)))
      (is (= :tested (:verdict s)) (:text s)))))
