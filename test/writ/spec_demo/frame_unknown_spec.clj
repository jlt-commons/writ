(ns writ.spec-demo.frame-unknown-spec
  "A frame naming a key the record does not have."
  (:require [writ.spec :refer [spec ann refine graph law changes]]))

(spec writ.spec-demo.member {:test false})

(refine Member [m {:id Nat, :email String, :points Nat, :nick (Opt String)}] true)
(refine Fresh  [m Member] (zero? (:points m)))
(refine Active [m Member] (pos? (:points m)))
(refine Pos    [n Nat] (pos? n))

(ann join     [Nat String -> Member])
(ann award [Fresh Pos -> Active])
(changes [Fresh award] [:pointz])

(ann award [Active Nat -> Active])
(changes [Active award] [:points])
(ann nickname [Member -> String])

(graph {:name membership})

(law join-starts-fresh
  (forall [id Nat, e String] (Fresh? (join id e))))

(law join-keeps-who
  (forall [id Nat, e String] (and (= id (:id (join id e))) (= e (:email (join id e))))))

(law award-adds
  (forall [m Member, n Nat] (= (:points (award m n)) (+ (:points m) n))))

(law the-nick-when-set
  (forall [m Member, s String] (= s (nickname (assoc m :nick s)))))

(law the-email-otherwise
  (forall [m Member] (= (:email m) (nickname (dissoc m :nick)))))
