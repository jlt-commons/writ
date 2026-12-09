(ns writ.lean.clj-model.throws
  "The model's throw outcome, for laws that say something throws (writ.lean.clj-model.laws).

   The ops of writ.lean.clj-model answer `Option CljM.V`, where `none` means both \"Clojure
   throws\" and \"no claim\". Throw mode translates a function into the result type

     CljM.R := ret (v : CljM.V) | thr | nc

   `ret v`: Jolt returns a value whose EDN is v; `thr`: Jolt throws (something other than a
   writ error); `nc`: no claim. `CljM.R.bind` short-circuits thr and nc, `CljM.R.lift` reads
   an op's answer (some v → ret v, none → nc), `CljM.R.throwsQ` is writ's `throws?` (ret →
   ret false, thr → ret true, nc → nc), and `CljM.R.toOpt` takes a result back to the Option
   sort (ret v → some v, thr and nc → none), so a law's model keeps the conformance statement
   of writ.lean.clj-model.boundary.

   The ops are unchanged. Where an op can throw, a Bool predicate is true only where Jolt
   throws (each checked against Jolt, writ.lean.clj-model-throws-test); the translator emits
   `if thrOp args then thr else R.lift (op args)`
   (writ.lean.clj-model.translate/throw-predicates). An op without a predicate is
   `R.lift (op args)`, so a throw there is no claim.

     CljM.thrNum1 a     inc dec - zero? pos? neg? on a non-number (nil, a string, …)
     CljM.thrNum2 a b   + - * < <= > >= with either operand not a number
     CljM.thrCount v    count of a boolean, number, character, keyword or symbol
     CljM.thrNth v k    nth (2 arguments) at an integer index: outside int range always; else
                        on nil never, on a list, vector, map entry or seq (ordered or not)
                        outside [0, count), on a string outside [0, code points), on a map,
                        set, boolean, number, character, keyword or symbol always

   Installed through the kernel like the model (`install!`), on first use."
  (:require [writ.lean.attrs :as attrs]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.clj-model :as m]))

(def R 'CljM.R)
(def ^:private OV '(Option CljM.V))

(defn- outside [n]
  (list 'Bool.not (list 'Bool.and '(<= 0 i) (list '< 'i n))))

(def ^:private forms
  [(list 'writ.lean.core/inductive 'CljM.R [] '(ret [v CljM.V]) '(thr) '(nc))
   (m/defm 'CljM.R.bind '[[x CljM.R] [f (=> CljM.V CljM.R)]] R
     '(match-as x CljM.R CljM.R (ret [v] (f v)) (thr CljM.R.thr) (nc CljM.R.nc)))
   (m/defm 'CljM.R.lift [['o OV]] R
     (list 'match-as 'o OV R '(none CljM.R.nc) '(some [v] (CljM.R.ret v))))
   (m/defm 'CljM.R.throwsQ '[[x CljM.R]] R
     '(match-as x CljM.R CljM.R (ret [v] (CljM.R.ret (CljM.V.vbool false)))
                (thr (CljM.R.ret (CljM.V.vbool true))) (nc CljM.R.nc)))
   (m/defm 'CljM.R.toOpt '[[x CljM.R]] OV
     (list 'match-as 'x R OV '(ret [v] (Option.some v)) (list 'thr m/noneV) (list 'nc m/noneV)))
   (m/defm 'CljM.thrNum1 '[[a CljM.V]] 'Bool (m/vm 'a 'Bool true '{vlong [[i] false] vdouble [[f] false]}))
   (m/defm 'CljM.thrNum2 '[[a CljM.V] [b CljM.V]] 'Bool
     (m/vm 'a 'Bool true '{vlong [[i] (CljM.thrNum1 b)] vdouble [[f] (CljM.thrNum1 b)]}))
   (m/defm 'CljM.thrCount '[[v CljM.V]] 'Bool
     (m/vm 'v 'Bool false '{vbool [[b] true] vlong [[i] true] vdouble [[f] true] vchar [[c] true]
                            vkw [[s] true] vsym [[s] true]}))
   (m/defm 'CljM.thrNthAt '[[v CljM.V] [i Int]] 'Bool
     (m/vm 'v 'Bool true {'vnil [[] false] 'vcons [['h 't] false] 'ventry [['k 'w 'r] false]
                          'vlist [['it] (outside '(Int.ofNat (CljM.clen it)))]
                          'vvec [['it] (outside '(Int.ofNat (CljM.clen it)))]
                          'vlseq [['o 'it] (outside '(Int.ofNat (CljM.clen it)))]
                          'vstr [['s] (outside '(Int.ofNat (List.length (String.toList s))))]}))
   (m/defm 'CljM.thrNth '[[v CljM.V] [k CljM.V]] 'Bool
     (m/vm 'k 'Bool false '{vlong [[i] (if (CljM.inInt i) (CljM.thrNthAt v i) true)]}))
   ;; R.lift matches on an Option, which the constructor lemmas do not enumerate: its own
   (list 'writ.lean.core/theorem 'CljM.R.lift_some '[v :- CljM.V]
         '(= CljM.R (CljM.R.lift (Option.some v)) (CljM.R.ret v)) '(rfl))
   (list 'writ.lean.core/theorem 'CljM.R.lift_none []
         (list '= R (list 'CljM.R.lift m/noneV) 'CljM.R.nc) '(rfl))
   (list 'writ.lean.core/theorem 'CljM.R.lift_bind
         '[x :- (Option CljM.V), f :- (=> CljM.V (Option CljM.V))]
         '(= CljM.R (CljM.R.lift (Option.bind x f)) (CljM.R.bind (CljM.R.lift x) (fn [v :- CljM.V] (CljM.R.lift (f v)))))
         '(cases x) '(all_goals (rfl)))])

(def ^:private lift-lemmas ["CljM.R.lift_some" "CljM.R.lift_none" "CljM.R.lift_bind"])

(defn installed? []
  (some? (env/lookup (a/env) (name/from-string "CljM.R.lift_bind"))))

(defn install!
  "Install the model (if needed), `CljM.R`, its ops and the throw predicates, and add R.lift's
   lemmas to the `clj_model` simp set (the other ops' lemmas are made on demand, as every
   op's). Idempotent."
  []
  (m/install-model!)
  (locking #'install!
    (when-not (installed?)
      (m/eval-forms! forms)
      (swap! state/lean-env
             (fn [e] (-> (attrs/add-to-simp-set e "clj_model" lift-lemmas)
                         (env/update-extension :clj-model-lemmas {} assoc "CljM.R.lift" lift-lemmas))))))
  :installed)

(defn evaluate
  "Have the kernel evaluate the throw-mode term `form` (of type `CljM.R`). Returns {:ret edn},
   :thr or :nc."
  [form]
  (let [r (m/evaluate (list 'CljM.R.toOpt form))]
    (if r
      {:ret (:some r)}
      (if (m/evaluate (list 'CljM.R.toOpt (list 'CljM.R.throwsQ form))) :thr :nc))))
