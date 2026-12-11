(ns writ.graph-util
  "Spec forms loaded in a namespace of their own, for what writ says of
  them."
  (:require [writ.spec :as spec]))

(def ^:private n (atom 0))

(defn graph-error
  "The error forms raise, written in a fresh spec namespace after
  (spec writ.nothing): the macro's, or the one the graph they make keeps
  for the check.  nil when there is none."
  [& forms]
  (let [nm (symbol (str "writ.graph-util.g" (swap! n inc) "-spec"))]
    (try
      (binding [*ns* *ns*]
        (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'ann ~'graph ~'refine ~'data ~'when ~'changes ~'by]]))
                   (~'spec ~'writ.nothing)
                   ~@forms)))
      (:graph-error (get @spec/registry nm))
      (catch Throwable e (ex-message e)))))

(defn graph-of
  "The graph forms make, as graph-error loads them: [name {:states
  :edges ...}], or nil."
  [& forms]
  (let [nm (symbol (str "writ.graph-util.g" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'ann ~'graph ~'refine ~'data ~'when ~'changes ~'by]]))
                 (~'spec ~'writ.nothing)
                 ~@forms)))
    (first (:graphs (get @spec/registry nm)))))

(defn spec-of
  "The registry entry forms make, as graph-error loads them."
  [& forms]
  (let [nm (symbol (str "writ.graph-util.g" (swap! n inc) "-spec"))]
    (binding [*ns* *ns*]
      (eval `(do (ns ~nm (:require [writ.spec :refer [~'spec ~'ann ~'graph ~'refine ~'data ~'when ~'changes ~'by]]))
                 (~'spec ~'writ.nothing)
                 ~@forms)))
    (get @spec/registry nm)))
