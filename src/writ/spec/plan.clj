(ns writ.spec.plan
  "A spec's types erased to writ's, and `elicit` and `plan`, which say
  what a spec has yet to state."
  (:require [clojure.string :as str]
            [writ.data :as dt]
            [writ.kind :as kind]
            [writ.spec.surface :refer [fail! registry]]
            [writ.spec.prop :refer [plain]]
            [writ.spec.static :refer [erase refines-of]]
            [writ.spec.graph :refer [graph-edges]]
            [writ.spec.behaviour :as behaviour]))

(defn tenv-of [data]
  (into {} (map (fn [f] (let [d (dt/parse f)] [(:name d) (dt/env d)]))) data))

(defn sig-str [{:keys [params ret]}]
  (str "[" (str/join " " (map pr-str params)) (when (seq params) " ") "-> " (pr-str ret) "]"))

(defn- calls-str [gs]
  (cond
    (map? gs) (str (when (seq (:through gs)) (str "\n    goes through: " (str/join ", " (:through gs))))
                   (when (seq (:not gs)) (str "\n    never reaches: " (str/join ", " (:not gs)))))
    (seq gs) (str "\n    calls exactly: " (str/join ", " gs))
    :else "\n    calls nothing outside clojure.core"))

(def ^:private elicit-asks
  [[:empty "What should each give for an empty collection or string: nothing, a default, or a refusal?"]
   [:zero-and-negative "What should each do at zero, and with a negative number where one can arrive?"]
   [:absent "When an optional value is missing, what should each do: skip it, use a default, or refuse?"]
   [:precision "How precise must each be, how does it round, and in what units?"]
   [:whole-life (str "Can what happens here be undone, cancelled, repeated, paused, or expire?"
                     " Each is a step the graph should have, or a question to record.")]])

(defn- elicit*
  "The decisions a spec's types raise, as [{:class :ask :fns|:graphs}]."
  [e]
  (let [refs (refines-of e)
        base #(plain (erase % refs))
        coll? #(or (= 'String %) (kind/index-type? %)
                   (and (seq? %) (contains? '#{List Vec Set Map} (first %))))
        opt? #(or (kind/opt-type? %) (and (kind/record-type? %) (some kind/opt-type? (vals %))))
        float? #(contains? '#{Float Double Float! Double!} %)
        ;; a type and every type inside it: (List Int) raises the sign of
        ;; its elements, a record the decisions of its keys
        parts (fn parts [t]
                (cons t (cond (kind/record-type? t) (mapcat parts (vals t))
                              (kind/index-type? t) (parts (:of (kind/index-parts t)))
                              (seq? t) (mapcat parts (rest t))
                              :else nil)))
        fns-where (fn [pred ret?]
                    (vec (sort (for [[f {:keys [params ret]}] (:anns e)
                                     :when (some pred (mapcat (comp parts base) (cond-> params ret? (conj ret))))]
                                 f))))
        by {:empty (fns-where coll? false)
            :zero-and-negative (fns-where #(contains? '#{Int Nat} %) false)
            :absent (fns-where opt? false)
            :precision (fns-where float? true)}
        graphs (vec (sort (map first (:graphs e))))]
    (vec (for [[k ask] elicit-asks
               :let [fs (get by k)]
               :when (if (= :whole-life k) (seq graphs) (seq fs))]
           (if (= :whole-life k)
             {:class k :ask ask :graphs graphs}
             {:class k :ask ask :fns fs})))))

(defn elicit
  "What to ask the spec's owner before the plan is confirmed: the
  decisions its types raise, which the code will make one way or another
  whether anyone chose it.  [{:class :ask :fns [f ...]}] per kind of
  decision, and :graphs for what a run's whole life may hold.  Each answer
  is a law, a state or a step, or a `question` until someone knows."
  [spec-ns]
  (require spec-ns)
  (elicit* (or (get @registry spec-ns) (fail! "`" spec-ns "` is not a spec namespace"))))

(defn- plan-type
  "Type t as the plan shows it: a refinement with its base and predicate."
  [refs t]
  (if-let [r (get refs (plain t))]
    (str (pr-str t) ", a " (pr-str (:base r)) " where " (pr-str (:pred r)))
    (pr-str t)))

(defn- plan-step
  "One step of a graph, as a line of the plan."
  [{:keys [from key tos guard else by own-when]}]
  (str "\n    " from " -" key "-> "
       (str/join " or " (map str tos))
       (when guard
         (str (when by (str " by " (str/join " or " (sort-by str by))))
              (when (or own-when (not by))
                (str " when " (pr-str (or own-when guard))))
              (if (= :keep else)
                ", else it stays"
                (str ", else to " else))))))

(defn- plan-graph-orders
  "Graph m's :never and :before orders, a line each."
  [m]
  (apply str (for [[k label] [[:never "never"] [:before "only through"]]
                   [a b] (get m k)]
               (if (= k :never)
                 (str "\n  " a " never leads to " b)
                 (str "\n  " b " is reached only through " a)))))

(defn- plan-graph-roles
  "Each role of graph m, and the steps it may take."
  [m]
  (let [steps (for [[from es] (:edges m), [[f] tos] es
                    :when (and (map? tos) (:by tos))
                    r (sort-by str (:by tos))]
                [r (str f " from " (name from))])]
    (when (seq steps)
      (str "\n  who may do what"
           (apply str (for [[r ss] (sort-by (comp str key) (group-by first steps))]
                        (str "\n    " r "  " (str/join ", " (map second ss)))))))))

(defn- plan-graph
  "Graph g of the plan: its start, states, steps, orders, final states and roles."
  [refs [gname m :as g]]
  (let [w (+ 2 (apply max 0 (map (comp count str) (keys (:states m)))))]
    (str "\n\ngraph `" gname "`"
         (when-let [st (:start m)] (str "\n  start: " (pr-str st)))
         "\n  states"
         (apply str (for [[s t] (:states m)]
                      (str "\n    " (format (str "%-" w "s") (str s)) (plan-type refs t))))
         "\n  steps"
         (apply str (map plan-step (graph-edges g)))
         (plan-graph-orders m)
         (when (seq (:final m))
           (str "\n  final: " (str/join ", " (map str (:final m)))))
         (plan-graph-roles m))))

(defn- plan-flows
  "The flows of fn f, a line each."
  [flows f]
  (apply str (for [[_ ps chains] (get flows f), c chains]
               (str "\n    flow: "
                    (str/join " -> " (map #(if (= :result %) "result" (str %)) c))))))

(defn- plan-loop-specs
  "The loop specs of fn f in spec e, with their invariants and measures."
  [e f]
  (apply str
         (for [{:keys [bindings opts]} (filter #(= f (:fn %)) (:loop-specs e))]
           (str "\n    loop-spec " f " " (pr-str bindings)
                (when-let [i (:invariant opts)] (str "\n      invariant: " (pr-str (nth i 2))))
                "\n      decreases: " (if-let [d (:decreases opts)] (pr-str d) "read off the loop guard")))))

(defn- plan-fn
  "Signed fn f of spec e: its signature, contract, loop specs, laws, flows and calls."
  [e flows calls f sig]
  (let [ls (for [{:keys [name prop]} (:laws e)
                 :when (contains? (set (filter symbol? (tree-seq coll? seq prop))) f)]
             name)]
    (str "\n  " f "  " (sig-str sig)
         (when-let [c (get-in e [:contracts f :requires])] (str "\n    requires: " (pr-str (nth c 2))))
         (when-let [c (get-in e [:contracts f :ensures])] (str "\n    ensures: " (pr-str (nth c 2))))
         (when-let [d (get-in e [:contracts f :decreases])] (str "\n    decreases: " (pr-str d)))
         (plan-loop-specs e f)
         (if (seq ls)
           (str "\n    laws: " (str/join ", " ls))
           "\n    laws: none")
         (plan-flows flows f)
         (when-let [gs (get calls f)] (calls-str gs)))))

(defn- plan-fns
  "The signed fns of spec e, sorted by name."
  [e flows calls]
  (when (seq (:anns e))
    (str "\n\nfns"
         (apply str
                (for [[f sig] (sort-by (comp str key) (:anns e))]
                  (plan-fn e flows calls f sig))))))

(defn- plan-recommends
  "The tests spec e recommends."
  [e]
  (when (seq (:recommends e))
    (str "\n\nrecommends"
         (apply str
                (for [[f {:keys [params test]}] (sort-by (comp str key) (:recommends e))]
                  (str "\n  " f " " (pr-str params) " " (pr-str test)))))))

(defn- plan-outside-wiring
  "The flows and calls spec e gives fns it does not sign."
  [e flows calls]
  (let [outside (sort-by str (remove (set (keys (:anns e)))
                                     (distinct (concat (keys calls) (keys flows)))))]
    (when (seq outside)
      (str "\n\nwiring outside the signed fns"
           (apply str (for [f outside]
                        (str "\n  " f
                             (plan-flows flows f)
                             (when-let [gs (get calls f)] (calls-str gs)))))))))

(defn- plan-assumes
  "What spec e assumes of code writ does not check."
  [e]
  (when (or (seq (:assumes e)) (seq (:assumptions e)))
    (str "\n\nassumes, of code writ does not check"
         (apply str (for [[q sig] (sort-by (comp str key) (:assumes e))]
                      (str "\n  " q "  " (sig-str sig))))
         (apply str (for [{:keys [name prop]} (:assumptions e)]
                      (str "\n  " name ": " (pr-str prop)))))))

(defn- plan-questions
  "Spec e's open questions."
  [e]
  (when (seq (:questions e))
    (str "\n\nopen questions"
         (apply str (for [{:keys [id text blocking]} (:questions e)]
                      (str "\n  " id (when blocking " (blocking)") ": " text))))))

(defn- plan-machines
  "Each machine of spec e and its transitions."
  [e]
  (apply str (for [[mname m] (:machines e)]
               (str "\n\nmachine `" mname "`: " (:step m) " steps it from " (pr-str (:start m))
                    (apply str (for [[st evs] (:transitions m), [ev to] evs]
                                 (str "\n  " (pr-str st) " -" (pr-str ev) "-> " (pr-str to))))))))

(defn- plan-asks
  "What to ask spec e's owner before the code decides."
  [e]
  (when-let [asks (seq (elicit* e))]
    (str "\n\nask the spec's owner, before the code decides"
         (apply str (for [{:keys [ask fns graphs]} asks]
                      (str "\n  " ask "\n    " (str/join ", " (or fns graphs))))))))

(defn- plan-routing
  "The routing line of a behaviour graph's plan, d (behaviour/describe)."
  [{:keys [routing errors]}]
  (let [{:keys [kind named-by calls route-laws open]} routing
        f (:fn routing)
        calls-shown (str/join ", " (for [[a b] calls] (str a " calls " b)))
        exact (fn [who] (str "; every edge is a route " who " take" (when (= who "it") "s")
                             ", and " who " take" (when (= who "it") "s") " no other"))]
    (str "\n  routing: "
         (case kind
           nil (if (seq errors) "not read, for the static errors" "read once there is code")
           :none "nowhere; the code does not route the graph (a caller does), so there is nothing to check"
           :steps (str "the steps call each other: " calls-shown (exact "they"))
           :driver (str "the driver `" f "`, " (if (= :entry named-by) "named by :entry" "found by its name")
                        (when (seq calls) (str ", and the steps: " calls-shown))
                        (exact (if (seq calls) "they" "it"))))
         (when (seq route-laws)
           (str "\n    left to laws, where its tests do not decide an outcome: " (str/join ", " route-laws)))
         (apply str (for [{:keys [path why]} open]
                      (str "\n    a path whose route writ cannot check, " why ": " (pr-str (:closed path))))))))

(defn- plan-loops
  "The loops of a behaviour graph, in the graph and in the code that
  routes it, and how each is shown to stop."
  [{:keys [graph-loops code-loops depth]}]
  (if (and (empty? graph-loops) (empty? code-loops))
    "\n  loops: none"
    (str "\n  loops"
         (apply str (for [[c passes?] graph-loops]
                      (str "\n    " (str/join " -> " c)
                           (if passes?
                             ", which passes on its input unchanged (the #same laws), so the steps on it compose over the paths that do not go round it"
                             (str ", which changes what it passes on: the steps it leads to walk runs, each cut off at :depth "
                                  depth ", and a law a cut-off run decides is inconclusive")))))
         (apply str (for [[f {:keys [bounded why]}] code-loops]
                      (if bounded
                        (str "\n    `" f "` loops over its states, which bound it: no path through it comes back to a state, so it stops")
                        (str "\n    `" f "` loops: " why "; check passes it only if it descends or has a :decreases measure")))))))

(defn- plan-behaviour-step
  "One step of a behaviour graph's plan."
  [{:keys [step i nested? edges outcomes reach laws notes]} target]
  (str "\n    " step "  "
       (if nested?
         (str "the spec " (first (behaviour/spec-of step)) ", by its interface")
         (str "fn `" step "`"))
       (when (zero? i) ", the first step")
       (apply str (for [[o t] edges] (str "\n      " o " -> " t)))
       "\n      outcomes: " outcomes
       (when (and reach (seq laws)) (str "\n      " reach))
       (let [w (+ 2 (apply max 0 (map (comp count str :name) laws)))]
         (apply str (for [{:keys [name about]} laws]
                      (str "\n        " (format (str "%-" w "s") (str name)) about))))
       (apply str (for [n notes] (str "\n      " n)))))

(defn- plan-behaviour
  "Behaviour spec e of spec-ns as a plan: its interface, its steps with
  how their outcomes are read and the laws they get, the routing, the
  loops and the static errors.  Nothing is run."
  [spec-ns e]
  (when (:behaviour-graph e)
    (let [d (behaviour/describe spec-ns e)
          w (+ 2 (apply max 0 (map (comp count str) (keys (:out d)))))]
      (str "\n\nbehaviour graph `" (:gname d) "`"
           (when (contains? e :in) (str "\n  in: " (pr-str (:in d))))
           (when (seq (:out d))
             (str "\n  out"
                  (apply str (for [[o t] (:out d)]
                               (str "\n    " (format (str "%-" w "s") (str o)) (pr-str t))))))
           (when (:no-code? d) (str "\n  `" (:target e) "` has no code yet: the steps are not read, and the laws not made"))
           "\n  steps"
           (apply str (map #(plan-behaviour-step % (:target e)) (:steps d)))
           (plan-routing d)
           (plan-loops d)
           (when (seq (:errors d))
             (str "\n  static errors"
                  (apply str (for [m (:errors d)] (str "\n    " m)))))))))

(defn plan
  "The spec as a plan a person can read and confirm, from the spec alone:
  each graph's states and steps, each signed fn with the laws that name
  it, its flows and its call set, and each machine.  Nothing is checked,
  and the target need not exist yet."
  [spec-ns]
  (require spec-ns)
  (let [e (or (get @registry spec-ns) (fail! "`" spec-ns "` is not a spec namespace"))
        _ (when-let [g (:graph-error e)] (throw (ex-info g {:writ/error true})))
        refs (refines-of e)
        flows (group-by first (:flows e))
        calls (into {} (:calls e))]
    (str "plan: " spec-ns " for " (:target e)
         (case (:require e)
           :proved " (every law must be proved)"
           :total " (every law, and every signed fn's totality, must be proved)"
           nil)
         (plan-behaviour spec-ns e)
         (apply str (map #(plan-graph refs %) (:graphs e)))
         (plan-fns e flows calls)
         (plan-recommends e)
         (plan-outside-wiring e flows calls)
         (plan-assumes e)
         (plan-questions e)
         (plan-machines e)
         (plan-asks e))))
