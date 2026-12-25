abbrev Basis (d : Nat) := List (Vec d)
def Contains {d} (u v : Basis d) :=
  ∀ y ∈ v, ∃ x ∈ u, Fits x y
def Small {d} (t : Nat) (u : Basis d) :=
  u ≠ [] ∧ u.length ≤ t ∧ ∀ x ∈ u, Box t x
