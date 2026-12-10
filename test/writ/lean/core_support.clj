(ns writ.lean.core-support
  "What the front-end tests share: a session over the Init test environment,
  restored after each namespace (Ansatz's isolated-session fixture), and
  evaluation by the kernel in place of Ansatz's compiled functions:
  (evals-to? '(f 3) '(Nat.succ 3)) elaborates both sides and asks the
  kernel whether they are definitionally equal.

  Ported from Ansatz's test/ansatz/fixtures.clj (Apache 2.0).  See NOTICE."
  (:require [writ.kernel.tc :as ktc]
            [writ.lean.core :as a]
            [writ.lean.env :as env]
            [writ.lean.name :as name]
            [writ.lean.state :as state]
            [writ.lean.surface.elaborate :as elab]
            [writ.lean.surface.ingest :as ingest]
            [writ.lean.test-env :as test-env]))

(defn isolated-session
  "A :once fixture: the session starts from the Init test environment and the
  env and structure registry are restored afterwards."
  [f]
  (let [saved-env @state/lean-env
        saved-structs @ingest/structure-registry]
    (try
      (a/init! @test-env/env)
      (f)
      (finally
        (reset! state/lean-env saved-env)
        (reset! ingest/structure-registry saved-structs)))))

(defn term
  "The surface form elaborated in the current env."
  [form]
  (elab/elaborate (a/env) form))

(defn evals-to?
  "Are the surface terms a and b definitionally equal in the kernel?"
  [a b]
  (ktc/def-eq? (ktc/mk-tc (a/env)) (term a) (term b)))

(defn runs-to?
  "Ansatz's (= value (f args…)) on a compiled function, asked of the kernel:
  does the surface application `form` reduce to `value`, a surface literal
  (a numeral, true/false, a vector) elaborated at form's type?"
  [form value]
  (let [env (a/env)
        t (term form)
        ty (ktc/infer-type (ktc/mk-tc env) t)]
    ;; as a definition body at ty: a bare numeral takes the declared type there
    (ktc/def-eq? (ktc/mk-tc env) t
                 (elab/elaborate-in-context env {} value ty {:definition-body value :definition-ret ty}))))

(defn decl
  "The declaration named s in the current env, realizing a reserved equation name."
  [s]
  (a/realize-const! s))

(defn has? [s] (some? (env/lookup (a/env) (name/from-string (str s)))))
