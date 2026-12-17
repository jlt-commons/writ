(ns writ.spec.action-live-rank
  "Proofs by a rank of the temporal properties about steps: □◇⟨A⟩_v
  (writ.spec.action-live), and a leads-to under a ◇□[A]_v premise (writ.spec.action),
  ◇□[A]_v → ◇p and ◇□[A]_v → □◇p.  Each is writ.spec.liveness-rank's proof with its
  obligations changed where the property is about steps; the kernel checks the
  composition (writ.lean.action-live), translated from Quint's lean/Quint/Liveness.lean
  (Apache-2.0, Copyright 2022 Informal Systems) and TLA+'s WF1 and lattice rules.

  □◇⟨A⟩_v.  m the rank, H the fair action that makes progress (:via, or the one fairness
  the property assumes); over each position's type and the :invariant region, as a
  ranking's:

    g#temporal:n:keep:tr       the transition keeps the type (T)
    g#temporal:n:rank:tr       every way the transition goes is a ⟨A⟩_v step, or one
                               to a rank no greater
    g#temporal:n:fair:tr       a transition of H: every way it goes that changes the
                               state is a ⟨A⟩_v step, or one to a smaller rank
    g#temporal:n:enabled:pos   a transition of H is enabled and changes the state

  so from any point on, with no ⟨A⟩_v step the rank never rises and H, enabled
  throughout, takes steps that lower it, which no natural number allows
  (Writ.Action.recurrent_by_rank).

  ◇□[A]_v → ◇p, → □◇p.  A ranking of ◇p (□◇p) whose rank: and fair: obligations
  range only over the steps that meet [A]_v: each also holds of a step that breaks it.
  From the point the premise holds on, every step meets it, and the ranking's argument
  (Quint's rank_wf_inv) runs over that suffix (Writ.Action.premise_suffix)."
  (:require [writ.spec.action-proof :as ap]
            [writ.spec.behaviour :as bh]
            [writ.spec.liveness :as lv]
            [writ.spec.liveness-par :as par]
            [writ.spec.liveness-rank :as lr]))

(defn goal-form
  "The test that the step from value `in` at position from to value x' at to is a
  ⟨A⟩_v step of □◇⟨A⟩_v f: A, and the view changed."
  [{:keys [act keep]} from to x']
  (let [a #(list 'boolean (bh/apply-pred act ['in %] 2))]
    (if (or (par/par? from) (par/par? to))
      ;; at a fork's position A and a view read the branch that moved last's value
      ;; (writ.spec.action-proof/focused); the whole state is every branch's
      (if (nil? keep)
        (let [same (ap/same-form nil from to x')
              fa (ap/focused from to x' a)]
          (if (false? same) fa (list 'and (list 'not same) fa)))
        (ap/focused from to x' #(let [same (ap/same-form keep from to %)]
                                  (if (false? same) (a %) (list 'and (list 'not same) (a %))))))
      (let [same (ap/same-form keep from to x')]
        (if (false? same) (a x') (list 'and (list 'not same) (a x')))))))

(defn- vars-unstated
  "Why a rank of a property about steps is not stated over e: its vars, which these
  obligations do not carry yet (writ.spec.liveness-rank's do)."
  [e]
  (when (seq (:behaviour-vars e))
    ["a rank of a property about steps, over a spec with vars, is not stated yet: its steps' A and view over the vars are not carried into these obligations"]))

(defn- under [h body] (if (true? h) body (list '=> h body)))

(defn- step-obligations
  "Each transition is a ⟨A⟩_v step or raises no rank; a fair one that changes the state
  is a ⟨A⟩_v step or lowers it."
  [ctx p {:keys [m nat J] :as sh} ts fair inner?]
  (let [f (:formula p)]
    (for [[i tr] (map-indexed vector ts)
          :when (inner? (:from tr))
          fair? (if (contains? fair i) [false true] [false])
          :let [{:keys [from to]} tr
                arrival (fn [x' _]
                          (list 'or
                                (list 'not (lr/in-region sh to x'))
                                (if fair? (list 'and (= to from) (list '= x' 'in)) false)
                                (goal-form f from to x')
                                (list 'and (nat to x') (nat from 'in)
                                      (list (if fair? '< '<=) (m to x') (m from 'in)))))]]
      (lr/obligation ctx p (str (if fair? "fair:" "rank:") (:id tr)) from
                     (under (J from 'in) (lr/run-form ctx tr arrival :all))
                     false))))

(defn- enabled-obligations
  "At every position, a transition of the fair action is enabled and changes the state."
  [ctx p {:keys [J]} ps ts fair inner?]
  (for [pos ps
        :when (inner? pos)
        :let [moves (for [[i tr] (map-indexed vector ts)
                          :when (and (contains? fair i) (= pos (:from tr)))]
                      (lr/run-form ctx tr (fn [x' _] (list 'not (list 'and (= (:to tr) pos) (list '= x' 'in)))) :some))]]
    (lr/obligation ctx p (str "enabled:" (lr/pos-name pos)) pos
                   (under (J pos 'in) (if (seq moves) (cons 'or moves) false))
                   (empty? moves))))

(defn- recurrent-plan
  "The ranking proof of □◇⟨A⟩_v p, as writ.spec.liveness-rank/plan gives one."
  [{:keys [e] :as ctx} p]
  (let [{:keys [ps ts fs]} (lr/transition-system ctx)
        A (lr/helpful e p)
        fair (set (keep-indexed (fn [i tr] (when (and (:action A) (lv/takes? (:action A) (lr/label-of tr))) i)) ts))
        ;; the rank, that it is a natural number, and the region, as a ranking of □◇q has them
        sh (lr/lifted ctx fs (lr/shape ctx (assoc p :formula {:kind :infinitely-often})))
        ;; a first wait step the fair action does not leave (writ-c7d.58): the rank runs
        ;; past it, under the fairness of the action that leaves it
        route (lr/entry-route e (assoc-in p [:formula :kind] :infinitely-often) A ps ts)
        entry (set (:entry route))
        inner? #(not (contains? entry %))
        why (cond-> (into (lr/unstated ctx p A ps ts) (vars-unstated e))
              (:why route) (conj (:why route)))
        laws (when (empty? why)
               (lr/relying-on-nested
                ts (concat (when (seq entry) (lr/entry-obligations ctx (assoc-in p [:formula :kind] :infinitely-often) sh ts route))
                       (lr/keep-obligations ctx p sh ts)
                       (step-obligations ctx p sh ts fair inner?)
                       (enabled-obligations ctx p sh ps ts fair inner?))))
        ts' (mapv #(select-keys % [:from :to]) ts)
        whole? (nil? (get-in p [:formula :keep]))
        strong? (= :strong (:kind A))
        opts (when (seq entry)
               {:entry entry :fair0 (:fair0 route) :strong0? (= :strong (get-in route [:F0 :kind]))})]
    {:ps ps :ts ts' :fair fair :strong? strong? :opts opts
     :code? (boolean (some #(not= :env (:kind %)) ts))
     :kind :action-recurrent :within? false :laws (vec laws) :unstated why
     :system! (fn [pname]
                ((requiring-resolve 'writ.lean.action-live/recurrent-system!) pname ps ts' fair whole? strong? opts))}))

(def ^:private base-kind {:action-eventually :eventually :action-infinitely-often :infinitely-often})

(defn- premise-plan
  "The ranking proof of ◇□[A]_v → ◇p (→ □◇p) p: the ranking of ◇p (□◇p) whose step
  obligations hold of a step that breaks [A]_v."
  [ctx p]
  (let [f (:formula p)
        base (base-kind (:kind f))
        p' (assoc-in p [:formula :kind] base)
        pl (lr/plan-with ctx p' (assoc (lr/shape ctx p') :ok (fn [from to x'] (ap/ok-form f from to x'))))
        whole? (nil? (:keep f))
        why (vars-unstated (:e ctx))]
    (assoc (cond-> pl (seq why) (-> (update :unstated into why) (assoc :laws [])))
           :kind (:kind f)
           :system! (fn [pname]
                      ((requiring-resolve 'writ.lean.action-live/premise-system!)
                       pname (assoc (select-keys pl [:ps :ts :fair :within? :strong?]) :kind base :whole? whole?))))))

(defn plan
  "The ranking proof of property p about steps, with :rank: {:ps :ts :fair :strong? :kind
  :within? :code? :laws :unstated :system!}, :system! the kernel's check of the
  composition given the property's name; nil for any other property."
  [ctx p]
  (when (contains? p :rank)
    (case (get-in p [:formula :kind])
      :action-recurrent (recurrent-plan ctx p)
      (:action-eventually :action-infinitely-often) (premise-plan ctx p)
      nil)))
