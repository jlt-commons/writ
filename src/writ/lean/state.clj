(ns writ.lean.state
  "The current environment and instance index, as atoms, for REPL use and
  for the layers above the meta layer.  The meta layer itself takes the
  environment as an argument.

  Ported from Ansatz's src/ansatz/state.clj (Apache 2.0).  See NOTICE.")

(defonce ^{:dynamic true
           :doc "The current environment (a value), or nil.  Dynamic so a build of several
  declarations can run on a private copy and commit it at once (writ.lean.core/atomically)."}
  lean-env (atom nil))
(defonce ^{:doc "The current instance index, or nil."} instance-index (atom nil))
