(ns writ.spec-demo.kernel-arities
  "Multi-arity fns for the kernel route: a short arity filling in defaults
  for a long one, and two arities that call each other.")

(defn clamp
  ([x] (clamp x 0 10))
  ([x lo hi] (max lo (min hi x))))

(defn countdown
  ([n] (if (pos? n) (countdown (dec n) 1) 0))
  ([n step] (countdown (- n step))))
