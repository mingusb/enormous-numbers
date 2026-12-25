abbrev Book := Nat → Seq
def dot (m : Nat) (x y : Seq) := sum (fun j => x j*y j) m
def admits (m k : Nat) (a : Book) :=
  (∀ i, i < k → a i 0 = 1) ∧
  (∀ i j, i < k → j < m → a i j = 1 ∨ a i j = -1) ∧
  ∀ i l, i < l → l < k → dot m (a i) (a l) ≤ 0
