(ns writ.lean.test-env
  "The Init environment the meta-layer tests run against: writ's Init subset
  (writ.kernel.init-env, admitted once per process) with Lean's bundled Init
  metadata (attributes and the instance registry, writ.lean.attrs), as a proof
  session has it.

  Ported from Ansatz's test/ansatz/test_env.clj (Apache 2.0).  See NOTICE."
  (:require [writ.kernel.init-env :as init-env]
            [writ.lean.attrs :as attrs]))

(def env
  "Init with its bundled metadata.  Admitting Init takes about a minute, once."
  (delay (attrs/with-bundled-metadata @init-env/env)))

(defn bundled-init-without
  "The Init test environment without the declarations named in `names` (as a dependency closure
  may omit them).  Ansatz replays Init in trust mode without them; here they are taken out of
  the admitted environment, whose other declarations stay as the kernel admitted them."
  [names]
  (update @env :constants
          (fn [cs] (into {} (remove (fn [[n _]] (contains? names (str n)))) cs))))
