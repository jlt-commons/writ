(ns writ.lean.clj-model.hints
  "writ's own proof of a law, read as hints for the kernel's script (writ-x9d.3).

  writ's prover reports how it proved a law (writ.prove/summary: `by induction on xs`,
  `generalising the accumulator of (reduce + 0 xs)`, …). The kernel route's default script
  does no induction, so a law writ proved that way is mostly :script-failed there. When the
  default script fails, the law is tried again by the scripts its proof suggests (`scripts`):

  - an accumulator generalised: the fold is argued by its invariant, `CljM.foldL_inv_long`
    (a fold from a long answers what its continuation K accepts when K accepts its start and
    each step from a long K accepts answers a long K accepts), K being what the law does with
    the fold's answer, the step argued at an Int and the decisions K's hypothesis leaves split
    (writ.lean.clj-model.lemmas, `clj_model_hyp_split`); else by `CljM.foldL_inv`, any value
    for long, the step argued at each constructor of the accumulator.

  An induction alone (`by induction on xs`) suggests nothing yet: induction on the list,
  the model and the hypothesis computed alike (proof/throw-induction-script), proved neither
  of sort-lemma-spec's laws writ proves so (insert-adds, permutation) and spent 57k and 69k
  more heartbeats on them, so it is not tried.

  A hint is only ever a script: the kernel checks the proof it gives against the law's
  conformance statement like any other, so a wrong hint costs the time it takes and nothing
  else. Nothing here is trusted."
  (:require [clojure.string :as str]
            [writ.lean.config :as config]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.clj-model.boundary :as b]
            [writ.lean.clj-model.lemmas]
            [writ.lean.clj-model.proof :as proof]))

(defn trace-hints
  "The hints writ's proof summary `proof` (a law result's :proof) gives: {:induction v, the
  binder's name as a string, :accumulator true}, or nil."
  [proof]
  (when (string? proof)
    (let [on (second (re-find #"^by induction on ([^\s,]+)" proof))
          acc (str/includes? proof "generalising the accumulator")]
      (when (or on acc)
        (cond-> {} on (assoc :induction on) acc (assoc :accumulator true))))))

(def ^:private fold-inv
  "`CljM.foldL_inv`: a fold answers what K accepts, when K accepts its start and each step
  from a value K accepts answers a value K accepts. By induction on the list."
  ['CljM.foldL_inv
   '[α :- Type, f :- (=> CljM.V (=> α (Option CljM.V))), K :- (=> CljM.V (Option Bool)), xs :- (List α), a :- CljM.V,
     h0 :- (= Bool (Option.isSome (K a)) true),
     hs :- (forall [v CljM.V, x α] (=> (= Bool (Option.isSome (K v)) true) (= Bool (Option.isSome (Option.bind (f v x) K)) true)))]
   '(= Bool (Option.isSome (Option.bind (CljM.foldL f a xs) K)) true)
   '[(induction xs generalizing a) (simp [CljM.foldL Option.bind]) (exact h0) (rename_i x t ih)
     (have hx := (hs a x h0)) (rw [CljM.foldL_cons])
     (cases hf (f a x)) (simp [hf Option.bind] at hx) (rename_i w) (simp [hf Option.bind] at hx)
     (simp [Option.bind]) (exact (ih w hx))]])

(def ^:private fold-inv-long
  "`CljM.foldL_inv_long`: the same over a long accumulator, each step from a long K accepts
  answering a long K accepts; the step is then argued at an Int, with no constructor to case."
  ['CljM.foldL_inv_long
   '[α :- Type, f :- (=> CljM.V (=> α (Option CljM.V))), K :- (=> CljM.V (Option Bool)), xs :- (List α), i :- Int,
     h0 :- (= Bool (Option.isSome (K (CljM.V.vlong i))) true),
     hs :- (forall [j Int, x α] (=> (= Bool (Option.isSome (K (CljM.V.vlong j))) true)
                                    (= Bool (Option.isSome (Option.bind (Option.bind (f (CljM.V.vlong j) x) CljM.decInt)
                                                                        (fn [k :- Int] (K (CljM.V.vlong k))))) true)))]
   '(= Bool (Option.isSome (Option.bind (CljM.foldL f (CljM.V.vlong i) xs) K)) true)
   '[(induction xs generalizing i) (simp [CljM.foldL Option.bind]) (exact h0) (rename_i x t ih)
     (have hx := (hs i x h0)) (rw [CljM.foldL_cons])
     (cases hf (f (CljM.V.vlong i) x)) (simp [hf Option.bind] at hx) (rename_i w) (cases w)
     (all_goals (simp [hf Option.bind CljM.decInt] at hx))
     (rename_i k) (simp [Option.bind]) (exact (ih k hx))]])

(defn- ensure!
  "Lemma `l` ([name params statement tactics]) in the session, proved off the clock (a lemma
  of the model's folds, the same for every law) the first time a law needs it."
  [[thm params stmt tactics]]
  (when-not (env/lookup (a/env) (name/from-string (str thm)))
    (config/off-the-clock #(binding [a/*verbose* false] (a/prove-theorem thm params stmt tactics))))
  thm)

(defn- fold-script
  "The script that argues law model n's fold by its invariant: over a long accumulator
  (`long?`, the step at an Int j), or any (the step at each constructor of the value)."
  [n long?]
  (let [s (symbol proof/simp-set)]
    (vec (concat
          [(list 'all_goals (list 'simp (conj (vec (proof/model-unfold n)) s)))
           (list 'apply (ensure! (if long? fold-inv-long fold-inv)))]
          ;; the step's goal; the start's is closed by the simp below
          (if long?
            ['(all_goals (try (intro j x h_lem0)))
             (list 'all_goals (list 'try (list 'simp [s 'Option.bind 'CljM.decInt] 'at 'h_lem0)))
             (list 'all_goals (list 'try (list 'simp [s 'Option.bind 'CljM.decInt])))]
            ['(all_goals (try (intro v x h_lem0))) '(all_goals (try (cases v)))
             (list 'all_goals (list 'try (list 'simp_all [s 'Option.bind])))])
          ['(repeat (clj_model_hyp_split))
           (list 'repeat '(any_goals (split_ifs)) (list 'all_goals (list 'try (list 'simp_all [s]))))
           '(repeat (clj_model_hyp_split))
           (list 'all_goals (list 'try (list 'simp_all [s 'Option.bind])))
           '(all_goals (try (omega)))]))))

(defn scripts
  "The scripts law model n is tried by, in order, for writ's proof hints h (`trace-hints`)."
  [n h]
  (when (:accumulator h)
    (let [{:keys [codecs ret-codec]} (b/info n)]
      (proof/prepare! (str n ".clj") codecs ret-codec))
    ;; lazily: the second only when the first does not prove it
    (lazy-seq (cons (fold-script n true) (lazy-seq [(fold-script n false)])))))

(def ^:dynamic *hints*
  "writ's proof hints for the law being checked (`trace-hints`), or nil."
  nil)

(defn prove!
  "Law model n proved by the scripts `*hints*` suggest, tried in turn: :proved, or nil when
  there is no hint or none proves it."
  [n]
  (some (fn [s] (try (b/prove-conforms! n s)
                     (catch Throwable t
                       (when (config/budget-error? t) (throw t))
                       nil)))
        (scripts n *hints*)))
