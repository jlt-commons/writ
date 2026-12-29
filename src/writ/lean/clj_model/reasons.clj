(ns writ.lean.clj-model.reasons
  "Why a law is not kernel-checked: aliases `writ.evidence/reasons`, the shared
   reason vocabulary across writ's prover, kernel route, and spec outcomes."
  (:require [writ.evidence :as evidence]))

(def reasons
  "reason → what it means, as the report says it."
  evidence/reasons)
