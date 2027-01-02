(ns writ.spec.report
  "The text of a check's report."
  (:require [clojure.walk :as walk]
            [clojure.string :as str]
            [writ.arity :as arity]
            [writ.evidence :as evidence]
            [writ.spec.plan :refer [sig-str]]
            [writ.trace :as trace]))

;; --- check ---------------------------------------------------------------------

(defn- as-shown
  "Law term t as the code it was made from reads: each destructured
  name by its name, and a step's parameter bound by let as the pattern
  its parameter list takes it apart with, so the names mean what they
  do there.  shown is the law's :shown (writ.spec.behaviour)."
  [{:keys [names params]} t]
  (let [pattern-let (fn [x]
                      (if (and (seq? x) (= 'let (first x)) (vector? (second x)) (= 2 (count (second x)))
                               (contains? params (first (second x))))
                        (apply list 'let [(get params (first (second x))) (second (second x))] (drop 2 x))
                        x))]
    (walk/prewalk (fn [x] (pattern-let (if (seq? x) (get names x x) x))) t)))

(defn- format-run
  "The run that breaks an invariant (writ.spec.behaviour-induction), for a failure."
  [run]
  (str "  the run: " (trace/show run)
       (when-let [{:keys [at value vars]} (get-in run [:meta :breaks])]
         (str "\n  it reaches " (pr-str at) " with " (pr-str value)
              (when (seq vars) (str ", the vars " (pr-str vars))) ", which breaks it"))
       "\n"))

(defn- format-cti
  "A counterexample to induction (writ.spec.behaviour-induction/cti), for a failure: the
  state it starts from and the one the transition reaches."
  [cti]
  (let [st (first (:states cti))
        l (last (:states cti))
        vars-of #(let [vs (select-keys % (:vars cti))] (when (seq vs) (str ", the vars " (pr-str vs))))]
    (str "  a counterexample to induction, a state that meets the invariant, which no run is shown to reach:\n"
         "    " (trace/show cti) "\n"
         "    from " (:step st) " entered on " (pr-str (:value st)) (vars-of st)
         (when (#{:step :end} (:kind l))
           (str ", to " (or (:step l) (:out l)) " on " (pr-str (:value l)) (vars-of l) ", which breaks it"))
         "\n")))

(defn- format-failure [{:keys [law counterexample detail original trial seed error prover-bug proof explain found-by shown run cti]}]
  (let [detail (if shown (map (fn [[t v]] [(as-shown shown t) v]) detail) detail)
        pad (apply max 0 (map (comp count str) (keys counterexample)))]
    (str (when prover-bug
           (str "writ bug: law `" law "` was proved (" proof ") but a test refutes it; "
                "please report this with the seed below.\n"))
         "law `" law "` fails"
         (if (seq counterexample)
           (str " for\n"
                (str/join "\n" (map (fn [[k v]] (str "  " k (apply str (repeat (- pad (count (str k))) " "))
                                                     " = " (pr-str v)))
                                    (sort-by (comp str key) counterexample))))
           "")
         "\n"
         (when explain (str "  " explain "\n"))
         (when run (format-run run))
         (when cti (format-cti cti))
         (str/join "\n" (map (fn [[t v]] (str "  " (pr-str t) " => " v)) detail))
         (when error (str "  " error))
         (when (and original (not= original counterexample))
           (str "\n  (shrunk from " (pr-str original) ", failing on test " trial ")"))
         (case found-by
           :solver "\n  (found by the solver, when no test did, and confirmed by running the code)"
           :tie (str "\n  (found at an input where the order of tied items decides the result,"
                     " when no random test made such a tie)")
           (when seed (str "\n  (replay with {:seed " seed "})"))))))

(defn- format-stuck
  "Where a failed proof search got stuck, for a report: the goal it could
  not close, in which induction case, and the facts it had.  A lemma that
  proves the goal from those facts would close it."
  [stuck]
  (let [one (fn [{:keys [case goal facts]}]
              (str "\n  stuck" (when (seq case) (str " in " (str/join ", within " (reverse case))))
                   " on\n      " goal
                   (when (seq facts)
                     (str "\n    given\n" (str/join "\n" (map #(str "      " %) facts))))))]
    (str (apply str (map one (take 2 stuck)))
         (when (seq stuck)
           "\n  A lemma that proves such a goal from what it is given would close it."))))

(defn unqualify-form
  "form with each namespace-qualified symbol shown by its name."
  [form]
  (walk/postwalk #(if (and (symbol? %) (namespace %)) (symbol (name %)) %) form))

(def thin-tests
  "Fewer trials than this meeting a law's hypothesis is a thin test."
  50)

(defn- abbreviated [x]
  (let [s (pr-str x)]
    (if (> (count s) 160) (str (subs s 0 157) "...") s)))

(defn quantifier-profile-text [law p]
  (let [qs (take 5 (reverse (sort-by :count (:quantifiers p))))]
    (str "\n  law `" law "` instantiation profile: " (:total p 0) " instantiations in "
         (:rounds p 0) " rounds"
         (when (:saturated p)
           "; stopped with instances pending at the cap: simplify the quantified test or its instantiation shape")
         (apply str
                (for [q qs]
                  (str "\n    " (:count q) " instantiations, generation " (:generation q)
                       ", view " (abbreviated (:view q)) ", fn " (abbreviated (:fn q))
                       (when (seq (:examples q)) (str ", keys " (abbreviated (:examples q))))
                       (when (:numeric-loop-warning q)
                         (str "; successive integer keys: review the instantiation shape for a matching loop"
                              " (a warning, not a verdict)"))))))))

(defn- report-head
  "The report's first line, and the problems the baseline already had."
  [{:keys [ok target spec baseline-problems]}]
  (str "writ.spec: " spec " against " target (if ok ": ok" ": FAILED")
       (when (seq baseline-problems) (str "\n\n" (str/join "\n" baseline-problems) "\n"))))

(defn- report-reuse
  "How many proved lemmas were on hand to reuse, and which were quarantined."
  [{:keys [reuse]}]
  (when reuse
    (str "\n  lemma reuse: " (:indexed reuse) " indexed, " (:candidates reuse)
         " candidates across " (:lookups reuse) " lookups"
         (apply str (for [{:keys [name message]} (:quarantined reuse)]
                      (str "\n  quarantined `" name "`: " message))))))

(defn- report-least-held
  "The fewest inputs that met a hypothesis among tested laws ts, if known."
  [ts]
  (some->> (seq (keep #(or (:held %) (some-> (:trials %) (- (or (:discarded %) 0)))) ts)) (apply min)))

(defn- report-tested-laws
  "The laws that were tested and not proved, after the proof count."
  [proof laws]
  (when-let [ts (seq (filter #(and (evidence/tested-only? %)
                                   (not (evidence/kernel-checked? %))
                                   (not (evidence/totality? %)))
                             laws))]
    (str (if (contains? #{:kernel :proved :total} (:require proof))
           (str "; tested, not proved: " (str/join ", " (map :law ts)))
           ;; proof not asked: tested is what the spec wants
           (str "; tested (the spec asks for no proof): " (str/join ", " (map :law ts))))
         (when-let [n (report-least-held ts)]
           (str " (each on at least " n " inputs that met its hypothesis)")))))

(defn- taken?
  "Did writ's kernel check law result r, under an assumption of its own or not?"
  [r]
  (= :kernel-checked (get-in r [:kernel :status])))

(defn- report-totality
  "How many signed fns were proved to return on every input their anns
  admit, those writ's kernel proved though writ only tested them, and
  which only ran without throwing."
  [proof laws]
  (when-let [{:keys [proved fns]} (:total proof)]
    (let [tested (filter #(and (evidence/totality? %) (evidence/tested-only? %)) laws)
          {ks true ts false} (group-by evidence/kernel-checked? tested)]
      (str "\n  " proved " of " fns " signed fns proved total"
           (when (seq ks)
             (str " (" (count ks) " by the kernel, though writ only tested them: "
                  (str/join ", " (map :fn ks)) ")"))
           (when (seq ts)
             (str "; threw on no test, not proved: " (str/join ", " (map :fn ts))
                  (when (= :proved (:require proof))
                    " (:require :total asks for their proof too)")))))))

(defn- report-proof-count
  "How many laws were proved, and how many of those for every input."
  [{:keys [proof laws]}]
  (when (and proof (pos? (:laws proof)))
    (str "\n  " (:proved proof) " of " (:laws proof) " laws proved"
         (when (and (:general proof) (pos? (:proved proof)))
           (str " (" (:general proof) " for every input, "
                (- (:proved proof) (:general proof)) " on particular values)"))
         (case (:require proof)
           :kernel " (the spec requires kernel-checked proofs)"
           :proved " (the spec requires proof)"
           :total " (the spec requires proof, of totality too)"
           nil)
         (report-tested-laws proof laws)
         (report-totality proof laws))))

(defn- report-kernel-count
  "How many of laws, of which summary counts n, writ's kernel checked, the
  ones among them writ only tested, and why the others were not."
  [summary laws n what]
  (let [only-tested (keep #(when (and (taken? %) (not (contains? #{:proved :evaluated} (:status %)))) (:law %)) laws)]
    (str "\n  " (:checked summary) " of " n " " what " checked by writ's kernel"
         (when (seq only-tested)
           (str "\n    proved by the kernel, though writ only tested them (" (count only-tested)
                "; their status is still writ's): " (str/join ", " only-tested)))
         (apply str (for [[a ls] (group-by #(get-in % [:kernel :assumes]) (filter taken? laws))
                          :when a]
                      (str "\n    checked assuming " a " (" (count ls) "): " (str/join ", " (map :law ls)))))
         (apply str (for [[reason c] (:not-checked summary)
                          :let [ls (keep #(when (= reason (get-in % [:kernel :reason])) (:law %)) laws)]]
                      (str "\n    not checked, " (evidence/reason-text reason) " (" c "): "
                           (str/join ", " ls)))))))

(defn- report-shell-kernel
  "What the kernel made of each shell law taken to it (writ.spec.fakes)."
  [{:keys [shell]}]
  (apply str (for [{:keys [name kernel]} shell :when kernel]
               (if (= :kernel-checked (:status kernel))
                 (str "\n  shell law `" name "` checked by writ's kernel for every input, each faked fn"
                      " read as its fake"
                      (when-let [a (:assumes kernel)] (str " (assuming " a ")")))
                 (str "\n  shell law `" name "` not checked by writ's kernel (" (clojure.core/name (:reason kernel))
                      ")" (when (:detail kernel) (str ": " (:detail kernel))))))))

(defn- report-kernel
  "How many laws writ's kernel checked, when the check asked (:kernel), and
  of the signed fns' totality laws and shell laws apart; then each shell
  law taken to it."
  [{:keys [kernel laws] :as report}]
  (str (when kernel
         (let [{tot true ls false} (group-by evidence/totality? laws)
               total (:total kernel)
               shell (:shell kernel)]
           (str (when (or (pos? (:laws kernel)) (and (nil? total) (nil? shell)))
                  (report-kernel-count kernel ls (:laws kernel) "laws"))
                (when total
                  (report-kernel-count total tot (:fns total) "signed fns' totality laws"))
                (when shell
                  (str "\n  " (:checked shell) " of " (:laws shell)
                       " shell laws checked by writ's kernel")))))
       (report-shell-kernel report)))

(defn- report-profiles
  "The quantifier instantiation profile of each law that has one."
  [{:keys [laws]}]
  (apply str (for [{l :law p :profile} laws :when p]
               (quantifier-profile-text l p))))

(defn- report-silent-laws
  "Each law that, on its own, tells no wrong answer from the right one."
  [silent]
  (apply str (for [{:keys [law fns]} silent]
               (str "\n  law `" law "` tells none of " (str/join ", " (map #(str "`" % "`'s") fns))
                    " stand-ins from the real fn: on its own it holds of a constant or a"
                    " truncated answer too. Say what the result must be"))))

(defn- report-one-sided
  "Each clause a test saw come out one way only, so it tests one side of it."
  [laws]
  (apply str (for [{:keys [law one-sided trials] :as r} laws
                   ;; a totality law's clause is the fn's call, true or not:
                   ;; only that it returns is tested
                   :when (and (evidence/tested-only? r) (not (evidence/totality? r))
                              ;; an invariant's obligation means its conclusion to hold
                              ;; whenever its hypothesis does
                              (not (str/includes? (str law) "#invariant:"))
                              ;; a model check's certificate: membership of the reachable set
                              ;; is one side by design at the first step
                              (not (evidence/certificate? r)))
                   [a side] one-sided]
               (str "\n  law `" law "`: " (pr-str a) " was never " side " in " trials
                    " trials, nor at an input the solver found. A clause that never turns"
                    " tests one side only: build inputs that turn it, or drop it if it always holds"))))

(defn- report-thin-tests
  "Each tested law whose hypothesis seldom held, so its test says little."
  [laws]
  (apply str (for [{:keys [law held trials] :as r} laws
                   :when (and (evidence/tested-only? r) held trials (< held thin-tests))]
               (str "\n  law `" law "` is thinly tested: its hypothesis held in " held " of "
                    trials " trials. Build inputs that meet it: a refinement, or values"
                    " picked from the ones the law is about"))))

(defn- report-law-notes
  "What the spec's own laws leave untried: for whoever owns the spec."
  [{:keys [laws silent]}]
  (let [notes (str (report-silent-laws silent)
                   (report-one-sided laws)
                   (report-thin-tests laws))]
    (when (seq notes)
      (str "\n  notes on the spec's laws, for whoever owns the spec (not failures of the code):"
           notes))))

(defn- report-open-questions
  "The spec's open questions that block nothing."
  [{:keys [questions]}]
  (apply str (for [{:keys [id text blocking]} questions :when (not blocking)]
               (str "\n  open question `" id "`: " text))))

(defn- report-assumes
  "What every proof here rests on: the assumptions tested but not proved."
  [{assumed :writ.spec/assumed}]
  (when-let [as (seq (remove :component assumed))]
    (str "\n  assumes, tested but not proved: "
         (str/join ", " (for [{f :fn sig :sig a :assumption} as]
                          (if f (str f " " (sig-str sig)) (str a)))))))

(defn- report-uses
  "Each spec this one uses: the laws it cites from it and the ones it skips."
  [{:keys [uses] assumed :writ.spec/assumed}]
  (apply str (for [{d :spec n :imported sk :skipped} uses
                   :let [fs (keep #(when (= d (:component %)) (:fn %)) assumed)]]
               (str "\n  uses " d ": " n (if (= 1 n) " proved law" " proved laws") " to cite"
                    (when (seq fs)
                      (str "; its fns " (str/join ", " (map #(str "`" (name %) "`") fs))
                           " are taken at that spec: typed, held to their :requires where the code"
                           " calls them, and not unfolded in proofs here"))
                    (apply str (for [[l why] sk]
                                 (str "\n    law `" l "` of " d " is not imported, being unproved: " why)))))))

(defn- report-interfaces
  "Each nested spec whose interface this spec's laws rely on: what its
  own check says of it, and the laws here that rest on it."
  [{:keys [interfaces]}]
  (apply str (for [{:keys [spec target ok interface laws]} interfaces
                   :let [by (group-by second interface)
                         shown (str/join ", " (for [st [:proved :tested :failed :inconclusive] :when (seq (get by st))]
                                                (str (count (get by st)) " " (name st))))]]
               (str "\n  relies on the interface of " target ", which " spec " checks: "
                    (if ok "it passes" "it FAILS")
                    (when (seq interface) (str ", its :out laws " shown))
                    (when (seq laws) (str "; " (count laws) (if (= 1 (count laws)) " law" " laws")
                                          " here rest on it, so hold only as it does: " (str/join ", " laws)))))))

(defn- report-proved
  "Each lemma and law proved, and how."
  [{:keys [lemmas laws]}]
  (str (apply str (for [{l :lemma p :proof st :status} lemmas :when (= :proved st)]
                    (str "\n  lemma `" l "` proved " p)))
       (apply str (for [{l :law p :proof st :status u :assumptions-used rel :relies} laws :when (= :proved st)]
                    (str "\n  law `" l "` proved " p
                         (when (seq u) (str "; assumes " (str/join ", " u)))
                         (when (seq rel) (str "; relies on the interface of " (str/join ", " rel))))))))

(defn- report-only-tested
  "Each law the spec lets off proof, and why."
  [{:keys [laws]}]
  (apply str (for [{l :law b :because st :status} laws :when b]
               (if (= :proved st)
                 (str "\n  law `" l "` is marked {:require :tested}, but it is now proved;"
                      " drop the marker so a regression is caught")
                 (str "\n  law `" l "` is only tested: " b)))))

(defn- report-explained-stuck
  "Where each tested law's proof search got stuck, when asked to explain."
  [{:keys [laws] explain :writ.spec/explain}]
  (when explain
    (apply str (for [{l :law st :status stuck :stuck} laws :when (and (= :tested st) (seq stuck))]
                 (str "\n  law `" l "`'s proof search" (subs (format-stuck stuck) 2))))))

(defn- report-rejected
  "The impostors each fn's laws rejected, when the check passed."
  [{:keys [ok rejected]}]
  (when ok
    (apply str (for [{f :fn n :laws imps :rejected} rejected]
                 (str "\n  `" f "`: " n (if (= 1 n) " law, " " laws, ")
                      (count imps) " impostors rejected ("
                      (str/join ", " (for [[k c] (sort-by key (frequencies (map :kind imps)))]
                                       (str c " " (name k))))
                      ")")))))

(defn- report-call-shape
  "What the spec says a fn calls: layers gs as a map, or the exact fns."
  [gs]
  (cond
    (map? gs) (str/join "; " (concat
                               (when (seq (:through gs))
                                 [(str "goes through " (str/join ", " (:through gs)))])
                               (when (seq (:not gs))
                                 [(str "never reaches " (str/join ", " (:not gs)))])))
    (seq gs) (str "calls exactly " (str/join ", " gs))
    :else "calls nothing outside clojure.core"))

(defn- report-calls-checked
  "The call graph checked of each fn, when the check passed."
  [{:keys [ok calls]}]
  (when ok
    (apply str (for [{f :fn gs :calls} calls]
                 (str "\n  `" f "` " (report-call-shape gs))))))

(defn- report-flows-checked
  "Each flow checked, when the check passed."
  [{:keys [ok flows]}]
  (when ok
    (apply str (for [{f :fn cs :chains} flows, c cs]
                 (str "\n  flow of `" f "`: " c)))))

(defn- report-machines-checked
  "How many transitions of each machine were checked, when the check passed."
  [{:keys [ok machines]}]
  (when ok
    (apply str (for [{m :machine n :states k :events} machines]
                 (str "\n  graph `" m "`: " (* n k) " transitions checked")))))

(defn- report-graph-ok
  "What was checked of graph g, which passed."
  [{g :graph n :edges u :writ.spec/unproved m :writ.spec/obligations k :writ.spec/steps run-n :runs held :writ.spec/held}]
  (let [m (or m 0) u (or u 0) k (or k 0)
        edges (fn [k] (str k (if (= 1 k) " edge" " edges")))
        flow (- n m)]
    (str "\n  graph `" g "`: "
         (when run-n (str run-n " runs walked, "))
         (cond (zero? m) (str (edges n) ", data flow checked against the signatures")
               (zero? u) (str (edges m) " proved")
               :else (str (- m u) " of " (edges m) " proved"))
         (when (pos? k)
           (str ", each of " (if (= 1 m) "its " "their ") k (if (= 1 k) " step" " steps")
                " taken"))
         (when (and (pos? m) (pos? flow))
           (str ", " flow " more checked against the signatures"))
         (when (seq held)
           (str ", holding the invariant of " (str/join " and " (map pr-str held)))))))

(defn- report-graphs-ok
  "What was checked of each graph that passed."
  [{:keys [graphs]}]
  (apply str (for [{st :status :as g} graphs
                   :when (= :ok st)]
               (report-graph-ok g))))

(defn- report-static-error
  "The static check's error, when it failed."
  [{:keys [static]}]
  (when-not (:ok static) (str "\n\n" (:error static))))

(defn- report-failed-assumptions
  "Each assumption the code it is about does not meet."
  [{assumed :writ.spec/assumed}]
  (apply str (for [{a :assumption why :why st :status :as r} assumed :when (= :failed st)]
               (str "\n\n"
                    (or why
                        (str/replace-first (format-failure (assoc r :law a))
                                           (str "law `" a "` fails")
                                           (str "assumption `" a "` does not hold of the code it is about")))
                    (when-not why
                      "\n  An assumption is a claim about code the spec does not check; fix the claim.")))))

(defn- report-problems
  "The check's problems, each in a paragraph of its own."
  [{:keys [problems]}]
  (apply str (map #(str "\n\n" %) problems)))

(defn- report-effects
  "Each `effects` form a fn does not keep."
  [{:keys [effects]}]
  (apply str (for [{:keys [errors]} effects, e errors] (str "\n\n" e))))

(defn- report-shell
  "Each shell law and fault that fails."
  [{:keys [shell]}]
  (apply str (for [{:keys [errors]} shell, e errors] (str "\n\n" e))))


(defn- report-recorded
  "Each recorded call or run the spec does not account for, and the step
  laws a recorded run kept no values to check."
  [{:keys [recorded]}]
  (str (apply str (for [{:keys [errors]} recorded, e errors] (str "\n\n" e)))
       (apply str (for [{:keys [unchecked]} recorded, u unchecked] (str "\n\n" u)))))

(defn- report-runners
  "Each runner that does more than connect its core."
  [{:keys [runners]}]
  (apply str (for [{:keys [errors]} runners, e errors] (str "\n\n" e))))

(defn- report-unsaid
  "Each constructor a fn returns that nothing in the spec names."
  [{:keys [unsaid]}]
  (apply str (for [{f :fn k :ctor args :args} unsaid]
               (str "\n\n`" f "` returns " k " for some inputs, " (pr-str (list* f args))
                    " among them, and nothing in the spec says when."
                    "\n  Say it: (fails " f " " k " (fn [...] ...)) if it is a failure, or a law of"
                    " when `" f "` returns it."))))

(defn- report-contradictions
  "Each pair of laws no code can meet together."
  [{contras :writ.spec/contradictions}]
  (apply str (for [{[a b] :laws at :at c :call} contras]
               (str "\n\nlaws `" a "` and `" b "` cannot both hold: at "
                    (str/join ", " (for [[x v] at] (str x " = " (pr-str v))))
                    ", no value of " (pr-str (unqualify-form c)) " meets both, so no code passes them"
                    " together (the solver shows it, and its certificate is checked)."
                    "\n  Fixing the code cannot help; the spec's owner must say which law is meant."))))

(defn- report-blocking-questions
  "The spec's open questions that block the next piece of work."
  [{:keys [questions]}]
  (apply str (for [{:keys [id text blocking]} questions :when blocking]
               (str "\n\nthe spec is not finished: open question `" id "` blocks the next piece of work"
                    "\n  " text
                    "\n  Ask the spec's owner. Write the answer into the spec as laws or states,"
                    " then remove the question."))))

(defn- report-ambiguous
  "Each name both the spec and the target define."
  [{:keys [target] ambiguous :writ.spec/ambiguous}]
  (apply str (for [{n :name :keys [where whose]} ambiguous]
               (str "\n\n`" n "` is defined by " where " and by " target
                    ", so a law cannot tell which one it means."
                    "\n  A law judges the code with the spec's own helpers, never the code's:"
                    "\n  rename " whose " `" n "`."))))

(defn- report-failed-runs
  "The runs of graph g that broke it."
  [g runs-failed]
  (when (seq runs-failed)
    (str "\n\ngraph `" g "` breaks on its runs"
         (apply str (for [rf runs-failed]
                      (str "\n  " (:reason rf)
                           (when (:path rf)
                             (str "\n    walked " (str/join " -> " (map pr-str (:path rf)))))
                           "\n    (replay with {:seed " (:seed rf) "})"))))))

(defn- report-graph-failures
  "Each graph's errors, broken rules and failed runs."
  [{:keys [graphs]}]
  (apply str (for [{g :graph :keys [errors rules runs-failed]} graphs]
               (str (apply str (map #(str "\n\n" %) errors))
                    (when (seq rules)
                      (str "\n\ngraph `" g "` breaks its own rules"
                           (apply str (map #(str "\n  " %) rules))))
                    (report-failed-runs g runs-failed)))))

(defn- report-machine-failures
  "Each machine whose step does not follow its table, or whose table is broken."
  [{:keys [machines]}]
  (apply str (for [{m :machine st :status :keys [shown errors step]} machines
                   :when (= :failed st)]
               (str (when (seq shown)
                      (str "\n\ngraph `" m "`: `" step "` does not follow its table"
                           (apply str (map #(str "\n  " %) shown))))
                    (when (seq errors)
                      (str "\n\ngraph `" m "`: the table breaks its own constraints"
                           (apply str (map #(str "\n  " %) errors))))))))

(defn- report-layer-breach
  "How fn f's calls go around the layers the spec gives it."
  [f unreached reached]
  (str "\n\nthe call graph of `" f "` is not the one the spec gives"
       (apply str (for [g unreached]
                    (str "\n  `" f "` does not reach `" g "`, which the spec says it goes through")))
       (apply str (for [p reached]
                    (str "\n  `" f "` reaches `" (peek p) "`, which the spec says it never does: "
                         (str/join " -> " (cons f (rest p))))))
       "\n  Call through the layers the spec names instead of around them."))

(defn- report-call-mismatch
  "How fn f's calls differ from the exact calls gs the spec gives it."
  [f gs missing extra]
  (str "\n\nthe call graph of `" f "` is not the one the spec gives"
       (apply str (for [g missing]
                    (str "\n  `" f "` does not call `" g
                         "`, which the spec says it calls")))
       (apply str (for [g extra]
                    (str "\n  `" f "` calls `" g
                         "`, which the spec does not list")))
       "\n  the spec says `" f "` calls "
       (if (seq gs) (str "exactly " (str/join ", " gs)) "nothing outside clojure.core")
       ". Call through the layers the spec names instead of around them."))

(defn- report-call-failures
  "Each fn whose call graph is not the one the spec gives."
  [{:keys [calls]}]
  (apply str (for [{f :fn gs :calls :keys [error missing extra unreached reached]} calls
                   :when (or error (seq missing) (seq extra) (seq unreached) (seq reached))]
               (cond
                 error (str "\n\n" error)
                 (map? gs) (report-layer-breach f unreached reached)
                 :else (report-call-mismatch f gs missing extra)))))

(defn- report-flow-failures
  "Each fn whose flow is not the one the spec gives."
  [{:keys [flows]}]
  (apply str (for [{f :fn :keys [errors]} flows :when (seq errors)]
               (str "\n\nthe flow of `" f "` is not the one the spec gives"
                    (apply str (map #(str "\n  " %) errors))
                    "\n  Pass each step what the step before it returns; the spec names the path"
                    " the data takes."))))

(defn- report-breach-match
  "The match of a type breach in failed law r's detail: the target fn
  that returned a value outside its type, and that type."
  [r]
  (some (fn [[_ v]] (when (string? v)
                      (re-find #"Writ: `([^`]+)` returns ([^,]+), but returned" v)))
        (:detail r)))

(defn- report-failed-laws
  "Each failed law.  A target fn that returned a value outside its type is
  the fault to fix first: every law that ran into it fails because of it,
  so it is said once, with one of them, and the rest named after it."
  [{:keys [laws]}]
  (let [failed (filter #(= :failed (:status %)) laws)
        breach (fn [r] (second (report-breach-match r)))
        by-fn (group-by breach failed)]
    (str (apply str (for [[f rs] (sort-by (comp str key) (dissoc by-fn nil))
                          :let [ret (some #(nth (report-breach-match %) 2) rs)]]
                      (str "\n\n`" f "` returns values outside " ret ": fix it first; laws that fail"
                           " because of it: " (str/join ", " (sort (map (comp str :law) rs)))
                           "\n" (format-failure (first (sort-by (comp count pr-str :counterexample) rs))))))
         (apply str (map #(str "\n\n" (format-failure %)) (get by-fn nil))))))

(defn- report-lemma-failures
  "Each lemma that failed its tests, then each that holds but is not proved."
  [{:keys [lemmas]}]
  (str (apply str (for [{l :lemma :as lr} lemmas :when (= :failed (:status lr))]
                    (str "\n\n" (str/replace-first (format-failure (assoc lr :law l)) "law `" "lemma `")
                         "\n  A lemma must hold: it is a law about the code, written to help prove the spec.")))
       (apply str (for [{l :lemma why :unproved st :status} lemmas :when (#{:unproved :tested} st)]
                    (str "\n\nlemma `" l "` holds in its tests but is not proved"
                         "\n  the prover: " (or why "no proof found")
                         "\n  A lemma must be proved before a law may cite it: give it a hint,"
                         "\n  or a lemma of its own.")))))

(defn- report-unproved-termination
  "Each termination law not proved, and how to prove it."
  [{:keys [laws]}]
  (apply str (for [{l :law why :unproved st :status stuck :stuck :as r} laws
                   :when (and (evidence/termination? r) (= :unproved st))
                   :let [f (first (str/split (str l) #":"))]]
               (str "\n\nlaw `" l "` (termination) is not proved, and termination must be"
                    "\n  proved; testing cannot stand in for it"
                    "\n  the prover: " (or why "no proof found")
                    (format-stuck stuck)
                    "\n  State the fact it needs as a lemma in the proof namespace and cite it:"
                    "\n  (decreases-via " f " {:use [the-lemma]})   ; every call of `" f "`"
                    "\n  (hint " l " {:use [the-lemma]})   ; this call only"
                    "\n  or choose a :decreases measure in the linear fragment the solver proves directly."))))

(defn- report-unproved-kernel-law
  "Law r, required to have `:kernel` evidence and not kernel-checked."
  [{l :law need :require k :kernel :as r}]
  (let [tot? (evidence/totality? r)
        who (if (and need (not tot?)) "law" "spec")
        has (if (evidence/writ-proved? r) "proved by writ" "tested")
        why (cond
              (nil? k) "the kernel did not run (pass :kernel true or drop :kernel false)"
              (evidence/kernel-assumes r) (str "checked only assuming " (evidence/kernel-assumes r))
              :else (str (evidence/reason-text (:reason k))
                         (when (:detail k) (str " (" (:detail k) ")"))))]
    (str "\n\nlaw `" l "` is " has ", not checked by writ's kernel, and the " who " requires kernel evidence"
         "\n  the kernel: " why
         (if tot?
           "\n  Check with the kernel enabled, or ask for :require :total or :require :proved."
           (str "\n  Check with the kernel enabled, or if it cannot be kernel-checked yet, lower its requirement:"
                "\n  (law " l " {:require :proved} ...)")))))

(defn- report-unproved-law
  "Law l, unmet for its required evidence, and how to satisfy it or say why not."
  [{l :law why :unproved need :require stuck :stuck g :graph :as r} spec-level]
  (if (= :kernel (or need spec-level))
    (report-unproved-kernel-law r)
    ;; a graph's law is let off proof in the graph, by its state and step
    (let [totality (evidence/totality? r)
          [_ state step] (when g (str/split (str l) #":"))
          step (some-> step (str/replace #"[.#].*$" ""))]
      (str "\n\nlaw `" l "` is tested, not proved, and the "
           ;; a totality law's need is the spec's :require :total, set on it
           (if (and need (not totality)) "law" "spec") " requires proof"
           "\n  the prover: " (or why "no proof found")
           (format-stuck stuck)
           (if totality
             ;; writ makes a fn's totality law: there is no law of the spec's
             ;; to say why on, and one of its name would be a second
             (str "\n  Prove it: state the lemma it needs as a law of its own, or check the"
                  "\n  spec with {:kernel true}: writ's kernel may prove it.  If it cannot be"
                  "\n  proved yet, ask for :require :proved, under which a fn's totality"
                  "\n  need only be tested:"
                  "\n  (spec ... {:require :proved})")
             (str "\n  Prove it: state it in terms the prover models, or state the lemma"
                  "\n  it needs as a law of its own.  If it cannot be proved yet, say why"
                  (if (and g state step)
                    (str " in the graph, and every report will show it:"
                         "\n  (graph " g " {... :tested {[:" state " " step "] \"...\"}})")
                    (str "\n  on the law, and every report will show it:"
                         "\n  (law " l " {:require :tested :because \"...\"} ...)"))))))))

(defn- report-unproved-laws
  "Each law other than termination whose required evidence was not met."
  [{:keys [laws proof]}]
  (let [spec-level (:require proof)]
    (apply str (for [{st :status :as r} laws
                     :when (and (= :unproved st) (not (evidence/termination? r)))]
                 (report-unproved-law r spec-level)))))

(defn- report-suggestions
  "The hint or lemma suggested for each lemma and law, or why there is none."
  [{:keys [lemmas laws]}]
  (apply str (for [{sg :suggestion :as x} (concat lemmas laws) :when sg]
               (str "\n\n" (if (:lemma x) (str "lemma `" (:lemma x)) (str "law `" (:law x))) "` "
                    (cond
                      (:hint sg) (str "is proved with this hint in the proof namespace:\n  "
                                      (pr-str (:hint sg)))
                      (:lemma sg) (str "is proved with this lemma in the proof namespace; it passes"
                                       " its tests and the prover proves it:\n  " (pr-str (:lemma sg)))
                      :else (str "has no suggestion: " (:none sg)))))))

(defn- report-open-outcomes
  "Each behaviour step whose outcomes its code does not show, which only
  its laws check."
  [{:keys [open-outcomes]}]
  (apply str (for [{:keys [step law paths partly]} open-outcomes
                   :let [ps (distinct (map :open paths))]]
               (str "\n  step `" step "`: its outcomes are not " (if partly "all " "") "read from its code ("
                    (str/join "; " ps) "); " law " and its edges' laws test them"))))

(defn- report-behaviour-notes
  "Each behaviour step whose laws do not range over what reaches it, and
  each route the routing code takes that writ cannot check."
  [{:keys [behaviour-notes]}]
  (apply str (for [n behaviour-notes] (str "\n  " n))))

(defn- report-inconclusive
  "Each law that rests on a run of a behaviour graph that was cut off."
  [{:keys [laws]}]
  (apply str (for [{l :law why :why} (filter #(= :inconclusive (:status %)) laws)]
               (str "\n\nlaw `" l "` is inconclusive: " why
                    "\n  A run that does not finish neither passes nor fails a law."))))

(defn- report-vacuous
  "Each law that says nothing of what the code does."
  [{:keys [laws]}]
  (apply str (map #(str "\n\nlaw `" (:law %) "` is vacuous: " (:why %)
                        ". A law must say what the code does.")
                  (filter #(= :vacuous (:status %)) laws))))

(defn- report-gaps
  "Each fn the spec does not pin down, and the stand-ins that pass its laws."
  [{:keys [gaps]}]
  (apply str (map (fn [{f :fn [s & more] :survivors}]
                    (str "\n\nthe spec does not pin down `" f "`: every law still holds when it "
                         s
                         (when (seq more)
                           (apply str (map #(str "\n  or when it " %) more)))
                         "\n  State what `" f "` must do, so that a law rejects this."))
                  gaps)))

(defn- report-off-graph
  "The fns no graph or machine steps through, when the check passed."
  [{:keys [ok off-graph]}]
  (when (and ok (seq off-graph))
    (str "\n  not a step of any graph: " (str/join ", " off-graph))))

(defn- report-unspecified
  "Each public fn the spec gives no signature."
  [{:keys [unspecified]}]
  (apply str (for [f unspecified]
               (str "\n\n`" f "` is public, but the spec gives it no signature, so nothing"
                    " checks it.\n  Sign it with `ann` if the plan has it; if it is a helper,"
                    " make it private with defn-."))))

(defn- report-invariants
  "What each invariant of a behaviour spec came to (writ.spec.behaviour-induction)."
  [{:keys [invariants]}]
  (apply str (for [{:keys [text]} invariants] (str "\n" text))))

(defn- report-temporals
  "What each temporal property of a behaviour spec came to (writ.spec.liveness-rank)."
  [{:keys [temporals]}]
  (apply str (for [{:keys [text]} temporals] (str "\n" text))))

(defn format-report
  "The report as text for an agent or a person: what failed and why.  An
  arity of a multi-arity fn, f%n to the checker, is written `f` (arity n)."
  [report]
  (arity/display
  (str (report-head report)
       (report-reuse report)
       (report-proof-count report)
       (report-kernel report)
       (report-profiles report)
       (report-law-notes report)
       (report-open-outcomes report)
       (report-behaviour-notes report)
       (report-invariants report)
       (report-temporals report)
       (report-open-questions report)
       (report-assumes report)
       (report-uses report)
       (report-interfaces report)
       (report-proved report)
       (report-only-tested report)
       (report-explained-stuck report)
       (report-rejected report)
       (report-calls-checked report)
       (report-flows-checked report)
       (report-machines-checked report)
       (report-graphs-ok report)
       (report-static-error report)
       (report-failed-assumptions report)
       (report-problems report)
       (report-unsaid report)
       (report-effects report)
       (report-shell report)
       (report-recorded report)
       (report-runners report)
       (report-contradictions report)
       (report-blocking-questions report)
       (report-ambiguous report)
       (report-graph-failures report)
       (report-machine-failures report)
       (report-call-failures report)
       (report-flow-failures report)
       (report-failed-laws report)
       (report-lemma-failures report)
       (report-unproved-termination report)
       (report-unproved-laws report)
       (report-inconclusive report)
       (report-suggestions report)
       (report-vacuous report)
       (report-gaps report)
       (report-off-graph report)
       (report-unspecified report))))
