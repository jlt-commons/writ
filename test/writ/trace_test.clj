(ns writ.trace-test
  "writ.trace, the one EDN format writ shows and reads a behaviour in:
  its shape, the reader that checks it, the conversions to and from the
  positions a walk keeps, and how it reads as text."
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [writ.trace :as trace]))

(def ^:private booked
  (trace/trace {:source :writ.run :kind :run :target 'app.tickets :in {:seat 5}
                :end [:booked {:seat 5}]}
               [{:kind :step :step 'reserve :value {:seat 5}}
                {:kind :outcome :step 'reserve :outcome :held :value {:seat 5}}
                {:kind :step :step 'pay :value {:seat 5}}
                {:kind :outcome :step 'pay :outcome :paid :value {:seat 5}}
                {:kind :end :out :booked :value {:seat 5}}]))

(deftest a-trace-has-the-shape-itf-has-in-edn
  (is (= 1 (:writ/trace booked)))
  (is (= [] (:vars booked)))
  (is (nil? (:loop booked)))
  (is (= 5 (count (:states booked))))
  (is (trace/trace? booked))
  (is (not (trace/trace? {:run 'x :trace []})))
  (is (= [] (trace/problems booked))))

(deftest the-validator-names-what-is-wrong
  (testing "not a trace at all"
    (is (seq (trace/problems {:states []})))
    (is (seq (trace/problems [1 2]))))
  (testing "a state of no kind, or missing what its kind needs"
    (is (some #(str/includes? % "state 1") (trace/problems (assoc booked :states [{:step 'a}]))))
    (is (some #(str/includes? % ":outcome")
              (trace/problems (assoc booked :states [{:kind :outcome :step 'a}]))))
    (is (some #(str/includes? % ":out")
              (trace/problems (assoc booked :states [{:kind :end}])))))
  (testing "a loop index past the states"
    (is (some #(str/includes? % ":loop") (trace/problems (assoc booked :loop 9)))))
  (testing "a key that is neither a field nor a declared var"
    (is (some #(str/includes? % "cart")
              (trace/problems (assoc booked :states [{:kind :step :step 'a 'cart []}]))))
    (is (= [] (trace/problems (assoc booked :vars ['cart] :states [{:kind :step :step 'a 'cart []}])))))
  (testing "branches and nested runs are checked too"
    (is (seq (trace/problems (assoc booked :states [{:kind :par :branches [[{:kind :nope}]]}]))))
    (is (seq (trace/problems (assoc booked :states [{:kind :outcome :step 'a :outcome :ok
                                                      :nested {:writ/trace 1 :states 3}}]))))))

(deftest positions-go-to-states-and-back
  (let [ps [{:kind :step :step 'a :v 1}
            {:kind :outcome :step 'a :outcome :ok :v 2 :own 3}
            {:par [[{:kind :step :step 'b :v 2}] [{:kind :step :step 'c :v 2}]]}
            {:kind :outcome :step 'b :outcome :ok}
            {:kind :end :out :done :v 2}]
        states (trace/states-of ps)]
    (is (= {:kind :outcome :step 'a :outcome :ok :value 2 :own 3} (second states)))
    (is (= {:kind :par :branches [[{:kind :step :step 'b :value 2}] [{:kind :step :step 'c :value 2}]]}
           (nth states 2)))
    (is (= ps (trace/positions (trace/trace {} states)))))
  (testing "writ.run's positions, which name no :kind"
    (is (= [{:kind :step :step 'a :value 1} {:kind :end :out :done}]
           (trace/states-of [{:step 'a :v 1} {:out :done}])))))

(deftest a-run-map-reads-as-a-trace-and-back
  (let [r {:run 'app.t :in 1 :digested true :error "kaput"
           :trace [{:step 'a :v 1} {:step 'a :outcome :ok :v 2
                                    :nested {:run 'app.n :in 1 :trace [{:step 'x} {:out :done}] :end [:done nil]}}]}
        t (trace/from-run r)]
    (is (= [] (trace/problems t)))
    (is (= {:source :writ.run :kind :run :target 'app.t :in 1 :digested true :error "kaput"} (:meta t)))
    (is (trace/trace? (get-in t [:states 1 :nested])))
    (testing "as-run gives the run map recorded reads, from a trace or the old shape"
      (let [back (trace/as-run t)]
        (is (= 'app.t (:run back)))
        (is (= 1 (:in back)))
        (is (true? (:digested back)))
        (is (= 'app.n (get-in back [:trace 1 :nested :run])))
        (is (= :done (get-in back [:trace 1 :nested :end 0]))))
      (is (= r (trace/as-run r))))))

(deftest a-walk-and-a-path-make-traces
  (let [w {:visits '[[a :ok] [b :ok]] :end [:done 3]
           :trace [{:kind :step :step 'a :v 1} {:kind :outcome :step 'a :outcome :ok :v 2}
                   {:kind :step :step 'b :v 2} {:kind :outcome :step 'b :outcome :ok :v 3}
                   {:kind :end :out :done :v 3}]}
        t (trace/of-walk w {:in 1})]
    (is (= :walk (get-in t [:meta :source])))
    (is (= [:done 3] (get-in t [:meta :end])))
    (is (= "a :ok -> b :ok -> :done" (trace/show t))))
  (testing "a static path through the graph"
    (is (= "a :ok -> b :retry (2 times) -> c" (trace/show (trace/path '[[a :ok] [b :retry] [b :retry]] 'c))))
    (is (= "a :ok -> :done" (trace/show (trace/path '[[a :ok]] :done))))
    (is (= "start" (trace/show (trace/path [] 'start))))))

(deftest a-trace-reads-as-text
  (is (= "reserve :held -> pay :paid -> :booked" (trace/show booked)))
  (testing "a step entered with another's between starts"
    (is (= "a :ok -> b starts -> c :ok -> b :ok -> :done"
           (trace/show (trace/trace {} (trace/states-of
                                         '[{:kind :step :step a} {:kind :outcome :step a :outcome :ok}
                                           {:kind :step :step b} {:kind :step :step c}
                                           {:kind :outcome :step c :outcome :ok}
                                           {:kind :outcome :step b :outcome :ok} {:kind :end :out :done}]))))))
  (testing "steps run at once, as branches"
    (is (= "a :ok -> [b :ok | c :ok] -> b&c :ok -> :done"
           (trace/show (trace/trace {} (trace/states-of
                                         '[{:step a} {:step a :outcome :ok}
                                           {:par [[{:step b} {:step b :outcome :ok}] [{:step c} {:step c :outcome :ok}]]}
                                           {:step b&c :outcome :ok} {:out :done}]))))))
  (testing "where a walk stopped"
    (is (= "a :ok -> b ... (cut off at 10 steps)"
           (trace/show (trace/trace {:cut-off 'b :depth 10} (trace/states-of '[{:step a} {:step a :outcome :ok}])))))
    (is (= "a :ok -> b (a result in none of the step's outcomes)"
           (trace/show (trace/trace {:stuck true} (trace/states-of '[{:step a} {:step a :outcome :ok} {:step b}])))))
    (is (= "a :ok -> b (stopped by \"kaput\")"
           (trace/show (trace/trace {:error "kaput"} (trace/states-of '[{:step a} {:step a :outcome :ok} {:step b}]))))))
  (testing "a lasso: the states from :loop on repeat forever"
    (is (= "a :ok -> then forever: b :wait -> c :ok"
           (trace/show (trace/trace {} (trace/states-of '[{:step a} {:step a :outcome :ok}
                                                          {:step b} {:step b :outcome :wait}
                                                          {:step c} {:step c :outcome :ok}])
                                    {:loop 2}))))))

(deftest traces-read-from-edn
  (let [s (pr-str [booked])]
    (is (= [booked] (trace/read-traces s))))
  (testing "a trace that does not validate is refused with what is wrong"
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"state 1"
                          (trace/read-traces (pr-str [(assoc booked :states [{:step 'a}])])))))
  (testing "one trace, not in a vector"
    (is (= [booked] (trace/read-traces (pr-str booked))))))
