(ns writ.spec-demo.quint-nondet-ex
  "quint's examples/language-features/nondetEx.qnt (Apache-2.0, Copyright 2022 Informal
  Systems): x and y move apart by v, drawn from 1..3 each step.  The state is {:x :y :delta
  :old-delta}.")

(defn- init
  "quint's `init`: v drawn (the input), x' = v, y' = -v."
  [{:keys [v]}]
  [:ready {:x v :y (- v) :delta v :old-delta v}])

(defn step
  "quint's `step` with v drawn."
  [s v]
  {:x (+ (:x s) v) :y (- (:y s) v) :delta v :old-delta (:delta s)})
