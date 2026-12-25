(ns writ.spec-demo.kernel-lemmas-proof
  "The lemma writ.spec-demo.kernel-lemmas-spec's laws cite in the kernel."
  (:require [writ.spec :refer [proof-of lemma]]))

(proof-of writ.spec-demo.kernel-lemmas-spec)

(lemma grade-in-range (forall [x Int] (<= 0 (writ.spec-demo.kernel-lemmas/grade x) 7)))
