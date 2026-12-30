(ns writ.spec-demo.kernel-built-edges-spec
  "Refinements whose :build makes values the model's cases of the base must still cover."
  (:require [writ.spec :refer [spec ann refine law]]
            [writ.spec-demo.kernel-model-edges :as e]))

(spec writ.spec-demo.kernel-model-edges)

(refine Reordered [r {:a Int, :b Int}] (<= (:a r) (:b r)) {:build e/reorder})
(refine Widened [r {:a Int}] (int? (:a r)) {:build e/widen})
(refine Small [n Nat] (< n 5) {:build e/clamp})
