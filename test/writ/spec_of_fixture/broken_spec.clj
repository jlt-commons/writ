(ns writ.spec-of-fixture.broken-spec
  "The spec of writ.spec-of-fixture.broken, which cannot load: it
  requires a namespace that is not there."
  (:require [writ.spec :refer [spec]]
            [writ.spec-of-fixture.not-there]))

(spec writ.spec-of-fixture.broken {:in {:n Int} :out [:done]})
