(ns writ.lean.action-live-test
  "□◇⟨A⟩_v and the ◇□[A]_v premise forms in writ's Lean library (writ.lean.action-live):
  the rules, and a behaviour graph's systems, each theorem proved from its obligations,
  held to its statement exactly and to the standard axioms; a missing obligation, or a
  theorem of something else, is refused."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [writ.lean.action-live :as al]
            [writ.lean.clj-model.laws :as laws]
            [writ.lean.core :as a]
            [writ.lean.core-support :as core-support]
            [writ.lean.reachable :as rch]
            [writ.lean.temporal :as tl]))

(use-fixtures :once core-support/isolated-session)

(def ^:private ps '[a b :done])
(def ^:private ts [{:from 'a :to 'b} {:from 'b :to 'a} {:from 'b :to :done}])

(defn- refusal [f]
  (try (f) nil (catch Exception e (:writ.lean.action-live/refused (ex-data e)))))

(deftest the-rules
  (laws/ensure-session!)
  (rch/install-library!)
  (is (= :installed (al/install-library!)))
  (doseq [r ["Writ.Action.recurrent_by_rank" "Writ.Action.premise_suffix"
             "Writ.Action.eventually_of_suffix" "Writ.Action.always_eventually_of_suffix"
             "Writ.Action.recurrent_of_suffix"]]
    (testing r
      (is (some? (rch/statement r)))
      (is (every? al/allowed-axioms (a/collect-axioms r))))))

(deftest recurrent-action-from-its-obligations
  (laws/ensure-session!)
  (doseq [whole? [false true] strong? [false true] fair [#{} #{0 2}]]
    (testing [whole? strong? fair]
      (let [r (al/recurrent-system! 'rec ps ts fair whole? strong?)]
        (is (= (str (:system r) ".live") (:theorem r)))
        (is (every? al/allowed-axioms (:axioms r))))))
  (testing "the obligations: a keep and a step per transition, a fair one per fair transition, enabled per position"
    (is (= [[:keep 0] [:keep 1] [:keep 2] [:step 0] [:fair 0] [:step 1] [:step 2] [:enabled 'a] [:enabled 'b] [:enabled :done]]
           (map first (al/recurrent-obligation-forms "G" ps ts #{0}))))))

(deftest recurrent-action-past-a-first-wait-step
  ;; action-notes-spec's shape: init, a wait step :begin leaves, then Machine and World
  (laws/ensure-session!)
  (let [ps '[init system]
        ts [{:from 'init :to 'system} {:from 'system :to 'system} {:from 'system :to 'system}]]
    (doseq [strong0? [false true] strong? [false true]]
      (testing [strong0? strong?]
        (let [r (al/recurrent-system! 'notes ps ts #{1} false strong? {:entry #{'init} :fair0 #{0} :strong0? strong0?})]
          (is (= (str (:system r) ".live") (:theorem r)))
          (is (every? al/allowed-axioms (:axioms r))))))
    (testing "the obligations skip init but for the entry action's enabledness there"
      (is (= [[:keep 0] [:keep 1] [:keep 2] [:step 1] [:fair 1] [:step 2] [:enabled 'system] [:entry-enabled 'init]]
             (map first (al/recurrent-obligation-forms "G" ps ts #{1} {:entry #{'init} :fair0 #{0}})))))))

(deftest premise-forms-from-their-obligations
  (laws/ensure-session!)
  (doseq [kind [:eventually :infinitely-often] within? [false true] whole? [false true] strong? [false true]]
    (testing [kind within? whole? strong?]
      (let [r (al/premise-system! 'prem {:ps ps :ts ts :fair #{1} :kind kind :within? within? :whole? whole? :strong? strong?})]
        (is (= (str (:system r) ".live") (:theorem r)))
        (is (every? al/allowed-axioms (:axioms r))))))
  (testing "a step obligation assumes the step meets [A]_v, right after its transition"
    (let [[_ [_ _ [_ & hs]]] (first (filter #(= [:step 0] (first %)) (al/premise-obligation-forms "G" ps ts #{} :eventually false)))]
      (is (= '(G.Ok th (G.State.mk G.Pos.p0 v st) (G.State.mk G.Pos.p1 v' st')) (nth hs 5))))))

(deftest a-theorem-of-anything-else-is-refused
  (laws/ensure-session!)
  (let [{G :system} (al/recurrent-system! 'rec ps ts #{0} false false)
        form (al/recurrent-form G ps false)]
    (testing "a weaker statement"
      (rch/eval-forms! [(list 'a/theorem (symbol (str G ".weak")) []
                              (list 'forall ['th :- (symbol (str G ".Theory"))] 'True)
                              '(intro th) '(exact True.intro))])
      (is (= :statement (refusal #(al/check-live! G (str G ".weak") "recurrent_statement" form)))))
    (testing "a proof by sorry rests on sorryAx"
      (binding [*out* (java.io.StringWriter.) *err* (java.io.StringWriter.)]
        (rch/eval-forms! [(list 'a/theorem (symbol (str G ".cheat")) [] form '(sorry))]))
      (is (= :axioms (refusal #(al/check-live! G (str G ".cheat") "recurrent_statement" form)))))
    (testing "no theorem"
      (is (= :missing (refusal #(al/check-live! G (str G ".nothing") "recurrent_statement" form)))))))

(defn- without [forms G obs drop]
  (let [obs (remove #(= drop (first %)) obs)
        A (symbol (str G ".assumptions"))
        weaker (list 'a/defn A ['th :- (symbol (str G ".Theory"))] 'Prop
                     (reduce (fn [acc p] (list 'And p acc)) (second (last obs)) (reverse (map second (butlast obs)))))]
    (mapv #(if (= A (second %)) weaker %) forms)))

(deftest a-missing-obligation-leaves-it-unproved
  (laws/ensure-session!)
  (rch/install-library!)
  (al/install-library!)
  (testing "□◇⟨A⟩_v without the fair step's obligation: that step may keep the rank"
    (let [G (al/system-name 'gap [ps ts :recurrent])
          forms (without (al/recurrent-forms G ps ts #{0} false false) G (al/recurrent-obligation-forms G ps ts #{0}) [:fair 0])]
      (is (thrown? Exception (binding [*out* (java.io.StringWriter.)] (rch/eval-forms! forms))))
      (is (nil? (rch/statement (str G ".live"))))))
  (testing "◇□[A]_v → ◇p without a step's obligation"
    (let [G (al/system-name 'gap [ps ts :premise])
          forms (without (al/premise-forms G {:ps ps :ts ts :fair #{1} :kind :eventually :within? false :whole? false :strong? false}) G
                         (al/premise-obligation-forms G ps ts #{1} :eventually false) [:step 0])]
      (is (thrown? Exception (binding [*out* (java.io.StringWriter.)] (rch/eval-forms! forms))))
      (is (nil? (rch/statement (str G ".live")))))))

(deftest a-build-that-fails-leaves-no-declarations
  ;; before, it kept G.Pos and the rest up to the failing form, and building again failed on
  ;; the first of them, "G.Pos: already declared" (writ-c7d.60)
  (laws/ensure-session!)
  (rch/install-library!)
  (al/install-library!)
  (let [G (al/system-name 'half [ps ts :recurrent])
        forms (al/recurrent-forms G ps ts #{0} false false)
        broken (without forms G (al/recurrent-obligation-forms G ps ts #{0}) [:fair 0])
        build #(binding [*out* (java.io.StringWriter.)] (tl/build-system! G (str G ".live") %))
        failure #(try (build %) "" (catch Exception e (str (ex-message e) " " (some-> (ex-cause e) ex-message))))]
    (is (thrown? Exception (build broken)))
    (is (nil? (rch/statement (str G ".Pos"))))
    (is (nil? (rch/statement (str G ".Theory"))))
    (testing "building again fails as the first build did, not on a declaration it left"
      (is (not (re-find #"already declared" (failure broken)))))
    (testing "building it once the cause is fixed succeeds"
      (build forms)
      (is (= (str G ".live")
             (:theorem (al/check-live! G (str G ".live") "recurrent_statement" (al/recurrent-form G ps false))))))))
