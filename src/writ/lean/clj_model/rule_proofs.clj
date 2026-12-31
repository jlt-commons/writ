(ns writ.lean.clj-model.rule-proofs
  "The tactic scripts that prove writ's rewrite rules' theorems (writ.lean.clj-model.rules).

  Not trusted: writ.lean.clj-model.rules states each theorem and has the kernel check the
  proof a script gives against it. The scripts follow the kernel route's default conformance
  script (writ.lean.clj-model.proof/compute-script): simp with the `clj_model` set (each op's
  constructor lemmas, made by kernel evaluation), split what is left, simp_all each branch,
  omega, after case splits on the rule's variables where a script asks for them."
  (:require [clojure.string :as str]
            [writ.lean.attrs :as attrs]
            [writ.lean.clj-model :as m]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.lists :as lists]
            [writ.lean.clj-model.maps :as maps]
            [writ.lean.clj-model.proof :as proof]
            [writ.lean.state :as state]))

(defn- thm [nm params stmt & tactics] (list* 'writ.lean.core/theorem nm params stmt tactics))

(def lemma-forms
  "Facts about chains and Option the scripts simp with. Kernel theorems (no axiom, no sorry,
   no native_decide); untrusted, as every proof here is checked by the kernel."
  [(thm 'CljMR.bind_none '[α :- Type, β :- Type, f :- (=> α (Option β))]
        (list '= '(Option β) (list 'Option.bind (list (symbol "@Option.none") 'α) 'f) (list (symbol "@Option.none") 'β))
        '(rfl))
   (thm 'CljMR.clen_append '[a :- CljM.V, b :- CljM.V, h :- (= Bool (CljMR.chain a) true)]
        '(= Nat (CljM.clen (CljM.appendC a b)) (+ (CljM.clen a) (CljM.clen b)))
        '(induction a) '(all_goals (simp_all [CljMR.chain CljM.clen CljM.appendC])) '(all_goals (try (omega))))
   (thm 'CljMR.append_nil '[a :- CljM.V, h :- (= Bool (CljMR.chain a) true)]
        '(= CljM.V (CljM.appendC a CljM.V.vnil) a)
        '(induction a) '(all_goals (simp_all [CljMR.chain CljM.appendC])))
   (thm 'CljMR.append_assoc '[a :- CljM.V, b :- CljM.V, c :- CljM.V]
        '(= CljM.V (CljM.appendC (CljM.appendC a b) c) (CljM.appendC a (CljM.appendC b c)))
        '(induction a) '(all_goals (simp_all [CljM.appendC])))
   (thm 'CljMR.clen_chars '[l :- (List Char)]
        '(= Nat (CljM.clen (CljM.charsC l)) (List.length l))
        '(induction l) '(all_goals (simp_all [CljM.clen CljM.charsC List.length])) '(all_goals (try (omega))))
   (thm 'CljMR.int_lt '[a :- Int, b :- Int]
        '(= Prop (Int.lt a b) (< a b))
        '(rfl))])


(defn install-simp-set!
  "The `clj_model` simp set's helpers and list lemmas (writ.lean.clj-model.proof's and .lists'),
   without the rest of its library (maps, open records, spelling: a third of the time to make
   it, and no rule's proof needs them): the scripts add each op's constructor lemmas as a
   statement needs them (`prepare!`)."
  []
  (swap! state/lean-env attrs/add-to-simp-set proof/simp-set proof/helper-defs)
  (b/install-codecs!)
  (lists/install! proof/simp-set))

(defn install!
  "Prove `lemma-forms` into the current env (the rules' session, which has the model)."
  []
  (doseq [f lemma-forms] (m/eval-forms! [f])))

;; ── Scripts ─────────────────────────────────────────────────────────────────────────────

(defn- consts [form]
  (->> (tree-seq coll? seq form) (filter symbol?) (map str)
       (filter #(str/starts-with? % "CljM.")) (remove #(str/starts-with? % "CljM.V.")) distinct))

(defn prepare!
  "The `clj_model` simp set, with the constructor lemmas of the ops statement s names (and of
   the ops their right sides name, transitively)."
  [s]
  (loop [todo (vec (concat (consts (:params s)) (consts (:stmt s)))) seen #{}]
    (let [new (remove seen todo)]
      (when (seq new)
        (let [made (proof/ensure-op-lemmas! new)
              env @state/lean-env]
          (recur (vec (concat (mapcat #(proof/model-ops env %) (mapcat val made))
                              (mapcat maps/companion-ops new)))
                 (into seen new)))))))

(defn- goal-from-lhs
  "The tactics that put the left side in place of its value, `rres`: the goal becomes
   `⟦rhs⟧ = ⟦lhs⟧` (each under norm for a value); hl stays, for a branch where the left side
   has no value."
  [{:keys [stmt]}]
  (let [[_ ty r _] stmt
        l (if (and (seq? r) (= 'Option.map (first r))) '(Option.map CljMR.norm (Option.some rres)) '(Option.some rres))]
    [(list 'change (list '= ty r l)) '(rw [(Eq.symm hl)])]))

(def ^:private unfold
  '[clj_model CljMR.norm CljMR.chain CljMR.bind_none CljMR.clen_append CljMR.append_nil
    CljMR.append_assoc CljMR.clen_chars CljMR.int_lt])

(def ^:private finish
  [(list 'repeat '(any_goals (first (split_ifs) (clj_model_split_find)))
         (list 'all_goals (list 'try (list 'simp_all unfold))))
   '(all_goals (try (subst_vars)))
   (list 'all_goals (list 'try (list 'simp_all unfold)))
   '(all_goals (try (omega)))])

(defn scripts
  "The tactic scripts tried on statement s, in order."
  [{:keys [vars] :as s}]
  (let [flip (goal-from-lhs s)
        values (map first (filter #(= :value (second %)) vars))
        chains (map first (filter #(= :elems (second %)) vars))
        cases-of (fn [vs] (when (seq vs)
                            (into [(list 'cases (first vs))] (map #(list 'all_goals (list 'cases %)) (rest vs)))))
        fns (map first (filter #(= :fn (second %)) vars))
        apps (for [f fns x values] [f x])
        simp1 [(list 'all_goals (list 'try (list 'simp unfold)))]
        script (fn [pre] (vec (concat flip pre simp1 finish)))
        ;; each case of a fn's answer at a value the rule names, and the truthiness of the
        ;; answer, where it is one
        answers (concat (map-indexed (fn [i [f x]]
                                       (let [c (list 'cases (symbol (str "hap" i)) (list f x))]
                                         (if (zero? i) c (list 'all_goals c))))
                                     apps)
                        ['(all_goals (try (rename_i hapv)))
                         '(all_goals (try (cases hbt (CljM.truthy hapv))))])]
    (cond-> [;; both sides the same term
             (conj flip '(rfl))
             (script nil)
             (vec (concat [(list 'simp_all unfold)] finish))]
      (seq apps) (conj (script answers))
      (seq chains) (conj (script (cases-of chains)))
      (<= 1 (count values) 2) (conj (script (cases-of values)))
      (and (seq chains) (<= 1 (count values) 1)) (conj (script (cases-of (concat values chains))))
      ;; and whether the filter of the elements after that value has one: the right side
      ;; reads it again (filter-cons)
      (and (seq apps) (seq chains))
      (conj (script (concat answers
                            (for [f fns e chains]
                              (list 'all_goals
                                    (list 'try (list 'cases 'hfl (list 'CljM.filterC (list 'fn '[x :- CljM.V] (list f 'x))
                                                                       'true e)))))))))))

(def script-heartbeats
  "Each script's budget: counted, so whether a script proves a rule is the same on every
   machine."
  3000000)

(def script-of
  "Theorem → the index in `scripts` of the script that proves it, for writ's own rules: a
   session tries only that one, so it does not search again for what is known. The kernel
   still checks the proof; one it does not admit leaves its rule refused. A theorem not here
   is tried with every script."
  '{CljMR.seq_nil 0 CljMR.seq_empty.list 0 CljMR.seq_empty.seq 0 CljMR.seq_empty.vector 0
   CljMR.seq_cons.list 0 CljMR.seq_cons.seq 0 CljMR.seq_cons.vector 0
   CljMR.seq_elems.seq 3 CljMR.seq_elems.vector 3 CljMR.first_nil 0
   CljMR.first_empty.list 0 CljMR.first_empty.seq 0 CljMR.first_empty.vector 0
   CljMR.first_cons.list 0 CljMR.first_cons.seq 0 CljMR.first_cons.vector 0
   CljMR.first_elems.list 1 CljMR.first_elems.seq 1 CljMR.first_elems.vector 1
   CljMR.rest_nil 0 CljMR.rest_empty.list 0 CljMR.rest_empty.seq 0
   CljMR.rest_empty.vector 0 CljMR.rest_cons.list 3 CljMR.rest_cons.seq 1
   CljMR.rest_cons.vector 3 CljMR.sequential_sq.list 0 CljMR.sequential_sq.seq 0
   CljMR.sequential_sq.vector 0 CljMR.sequential_nil 0 CljMR.count_nil 0
   CljMR.count_empty.list 0 CljMR.count_empty.seq 0 CljMR.count_empty.vector 0
   CljMR.count_cons.list 0 CljMR.count_cons.seq 0 CljMR.count_cons.vector 0
   CljMR.count_app.list 1 CljMR.count_app.seq 1 CljMR.count_app.vector 1
   CljMR.elems_nil 0 CljMR.elems_sq.list 0 CljMR.elems_sq.seq 0 CljMR.elems_sq.vector 0
   CljMR.app_nil 0 CljMR.app_cons 0 CljMR.app_nil_r 1 CljMR.app_assoc 1 CljMR.not_nil 0
   CljMR.not_sq.list 0 CljMR.not_sq.seq 0 CljMR.not_sq.vector 0 CljMR.filter_nil 0
   CljMR.filter_empty.list 0 CljMR.filter_empty.seq 0 CljMR.filter_empty.vector 0
   CljMR.filter_cons.list 7 CljMR.filter_cons.seq 7 CljMR.filter_cons.vector 7
   CljMR.filter_elems.list 4 CljMR.filter_elems.seq 4 CljMR.filter_elems.vector 4
   CljMR.map_nil 0 CljMR.map_empty.list 0 CljMR.map_empty.seq 0 CljMR.map_empty.vector 0
   CljMR.map_cons.list 1 CljMR.map_cons.seq 1 CljMR.map_cons.vector 1
   CljMR.map_elems.list 4 CljMR.map_elems.seq 4 CljMR.map_elems.vector 4
   CljMR.not__def 1 CljMR.even_def 3 CljMR.boolean_def 1 CljMR.le3 1 CljMR.lt3 1
   CljMR.ge3 1 CljMR.gt3 1 CljMR.eq3 1 CljMR.every_nil 0 CljMR.every_empty.list 0
   CljMR.every_empty.seq 0 CljMR.every_empty.vector 0 CljMR.every_cons.list 0
   CljMR.every_cons.seq 0 CljMR.every_cons.vector 0 CljMR.every_elems.list 4
   CljMR.every_elems.seq 4 CljMR.every_elems.vector 4 CljMR.some_nil 0
   CljMR.some_empty.list 0 CljMR.some_empty.seq 0 CljMR.some_empty.vector 0
   CljMR.some_cons.list 3 CljMR.some_cons.seq 3 CljMR.some_cons.vector 3
   CljMR.some_elems.list 4 CljMR.some_elems.seq 4 CljMR.some_elems.vector 4
   CljMR.take_nil 3 CljMR.take_empty.list 3 CljMR.take_empty.seq 3
   CljMR.take_empty.vector 3 CljMR.take_elems.list 3 CljMR.take_elems.seq 3
   CljMR.take_elems.vector 3 CljMR.keep_nil 0 CljMR.keep_empty.list 0
   CljMR.keep_empty.seq 0 CljMR.keep_empty.vector 0 CljMR.keep_cons.list 3
   CljMR.keep_cons.seq 3 CljMR.keep_cons.vector 3 CljMR.keep_elems.list 4
   CljMR.keep_elems.seq 4 CljMR.keep_elems.vector 4 CljMR.mapcat_nil 0
   CljMR.mapcat_empty.list 0 CljMR.mapcat_empty.seq 0 CljMR.mapcat_empty.vector 0
   CljMR.mapcat_elems.list 4 CljMR.mapcat_elems.seq 4 CljMR.mapcat_elems.vector 4
   CljMR.reverse_nil 0 CljMR.reverse_empty.list 0 CljMR.reverse_empty.seq 0
   CljMR.reverse_empty.vector 0 CljMR.reverse_elems.list 1 CljMR.reverse_elems.seq 1
   CljMR.reverse_elems.vector 1 CljMR.vec_def 0 CljMR.mapv_def 4 CljMR.filterv_def 4
   CljMR.not_any_def 1 CljMR.abs_def 3})

(def unproved
  "writ's rules some theorem of which no script proves, as of this table: not tried again
   each session, so tested, never proved (docs/trusted-base.md lists them)."
  '#{cons-def count-elems drop-cons drop-empty drop-nil empty-def every-app false?-def
     filter-app mapcat-cons next-def odd-def remove-def rest-elems reverse-cons second-def
     seq-elems take-cons true?-def
     ;; proved, by a script that takes over a minute: too slow to run each session
     take-elems})

(defn scripts-for
  "The scripts to try on statement s: the known one, else all of them."
  [s]
  (let [all (scripts s)]
    (if-let [i (get script-of (:name s))] [(nth all i)] all)))
