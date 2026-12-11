(ns writ.spec-demo.member-frame-spec
  "The member graph with frames: an award changes a member's points and
  nothing else."
  (:require [writ.spec :refer [spec ann refine graph law changes]]))

(spec writ.spec-demo.member)

(refine Member [m {:id Nat, :email String, :points Nat, :nick (Opt String)}] true)
(refine Fresh  [m Member] (zero? (:points m)))
(refine Active [m Member] (pos? (:points m)))
(refine Pos    [n Nat] (pos? n))

(ann join     [Nat String -> Member])
(ann award [Fresh Pos -> Active])
(changes [Fresh award] [:points])

(ann award [Active Nat -> Active])
(changes [Active award] [:points])
(ann nickname [Member -> String])

(graph {:name membership})

(law join-starts-fresh
  (forall [id Nat, e String] (Fresh? (join id e))))

(law join-keeps-who
  (forall [id Nat, e String] (and (= id (:id (join id e))) (= e (:email (join id e))))))

(law award-adds
  (forall [m Active, n Nat] (= (:points (award m n)) (+ (:points m) n))))

(law the-nick-when-set
  (forall [m Member, s String] (= s (nickname (assoc m :nick s)))))

(law the-email-otherwise
  (forall [m Member] (= (:email m) (nickname (dissoc m :nick)))))
