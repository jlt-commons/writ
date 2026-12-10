;; Compatibility facade; implementation follows Lean in writ.lean.tactic.omega.core.
(ns writ.lean.tactic.omega.fm
  "Fourier-Motzkin entry points, over writ.lean.tactic.omega.core.

  Ported from Ansatz's src/ansatz/tactic/omega/fm.clj (Apache 2.0). See NOTICE."
  (:require [writ.lean.tactic.omega.core :as impl]))

(def solve-equalities impl/solve-equalities)
(def solve impl/solve)
