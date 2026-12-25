(ns writ.spec-demo.kernel-lemmas-spec
  "Laws over several grades, which the kernel checks within its budget by citing the proof
   namespace's lemma that a grade is 0 to 7 (writ.lean.clj-model-lemmas-test)."
  (:require [writ.spec :refer [spec ann law]]))

(spec writ.spec-demo.kernel-lemmas)

(ann grade [Int -> Int])

(law three-grades (forall [x Int, y Int, z Int] (<= (+ (grade x) (grade y) (grade z)) 21)))
