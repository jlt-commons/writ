(ns writ.spec-demo.member-spec
  "A member is a map with named keys, typed per key; :nick may be absent."
  (:require [writ.spec :refer [spec ann refine graph law]]))

(spec writ.spec-demo.member)

(refine Member [m {:id Nat, :email String, :points Nat, :nick (Opt String)}] true)
(refine Fresh  [m Member] (zero? (:points m)))
(refine Active [m Member] (pos? (:points m)))
(refine Pos    [n Nat] (pos? n))

(ann join     [Nat String -> Member])
(ann award [Fresh Pos -> Active])

(ann award [Active Nat -> Active])
(ann nickname [Member -> String])

(graph {:name membership})

(law join-starts-fresh
  (forall [id Nat, e String] (Fresh? (join id e))))

(law join-keeps-who
  (forall [id Nat, e String] (and (= id (:id (join id e))) (= e (:email (join id e))))))

(law award-adds
  (forall [m Active, n Nat] (= (:points (award m n)) (+ (:points m) n))))

;; compared with same: m is an open record, and a NaN under a key it does not name makes two
;; maps dissoc builds unequal under =
(law award-touches-only-points
  (forall [m Active, n Nat] (writ.spec/same (dissoc (award m n) :points) (dissoc m :points))))

(law the-nick-when-set
  (forall [m Member, s String] (= s (nickname (assoc m :nick s)))))

(law the-email-otherwise
  (forall [m Member] (= (:email m) (nickname (dissoc m :nick)))))
