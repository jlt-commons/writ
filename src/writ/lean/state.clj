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

(defonce ^:private prepared (atom {}))

(defn prepared-ns
  "The namespace `sym`, made by create-ns and then set up by (setup ns) once per process:
  where generated declaration forms are evaluated.  create-ns publishes a namespace before
  its set-up has referred clojure.core or added its aliases, so a caller that found it with
  find-ns while another thread was still setting it up would evaluate forms there that do
  not resolve; here a second caller waits until the set-up is done."
  [sym setup]
  (let [made (delay (let [n (create-ns sym)] (setup n) n))]
    @(get (swap! prepared #(if (contains? % sym) % (assoc % sym made))) sym)))
