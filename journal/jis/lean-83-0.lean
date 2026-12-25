def room (S : Grid) (m : Nat) :=
  ∃ z : Nat → Cell, (∀ i, i < m → S (z i).1 (z i).2) ∧
    ∀ i j, i < m → j < m → z i = z j → i = j
def edges (S : Grid) (lo hi : List Cell) :=
  ∀ x y, S x y →
    ((y = 0 ∨ ¬S x (y-1)) → (x,y) ∈ lo) ∧
    ((¬S x (y+1)) → (x,y) ∈ hi)
