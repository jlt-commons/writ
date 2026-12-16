(ns writ.spec-demo.exact-spec
  "Laws that hold of a record that carries only the keys it names, but
  not of every record: a record is open, and a value may hold more keys.
  No proof may claim them, and the tester, drawing a record now and then
  with a key it does not name, refutes them."
  (:require [writ.spec :refer [spec ann graph law refine]]))

(spec writ.spec-demo.member {:test false})

(ann join     [Nat String -> {:id Nat, :email String, :points Nat, :nick (Opt String)}])
(ann award    [{:id Nat, :email String, :points Nat, :nick (Opt String)} Nat -> {:id Nat, :email String, :points Nat, :nick (Opt String)}])
(ann nickname [{:id Nat, :email String, :points Nat, :nick (Opt String)} -> String])

(refine M {:id Nat, :email String, :points Nat, :nick (Opt String)})

(graph {:name members})

(law an-award-has-its-keys-and-no-more
  (forall [m {:id Nat, :email String, :points Nat, :nick (Opt String)}, n Nat] (<= 3 (count (award m n)) 4)))

(law an-award-is-its-keys
  (forall [m {:id Nat, :email String, :points Nat, :nick (Opt String)}, n Nat]
    (= (dissoc (award m n) :nick) {:id (:id m) :email (:email m) :points (+ n (:points m))})))
