(ns writ.kernel.init-env
  "Lean's Init subset (resources/writ/kernel/init.ndjson.gz, the init-medium
  export from Ansatz, Apache 2.0), read and admitted once per process: the
  environment the tests ported from Ansatz's bundled-Init tests run
  against.  Admitting it takes about twenty seconds; the test runner runs
  the namespaces that need it in one process (writ.test-runner/together)."
  (:require [clojure.java.io :as io]
            [writ.kernel.env :as env]
            [writ.kernel.export :as export]
            [writ.kernel.inductive :as ind])
  (:import [java.util.zip GZIPInputStream]))

(def resource "writ/kernel/init.ndjson.gz")

(def decls
  "The Init export's items in file order."
  (delay
    (with-open [in (GZIPInputStream. (io/input-stream (io/resource resource)))]
      (vec (export/read-declarations in)))))

(def env
  "The Init export admitted from the empty environment."
  (delay (reduce ind/add-item env/empty-env @decls)))
