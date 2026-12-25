abbrev Pair := Nat × Nat
abbrev Dye := Nat → Nat → Nat
def points (r : Nat) (p : Pair) :=
  p.1 :: (List.range r).map (fun i => p.1 + p.2^(i+1))
def all (n N : Nat) := ∀ C : Dye, (∀ x y, C x y < n) → present n N C
def size (n : Nat) := minimum (all n)
def fiftiethEntry := Powers.size fortyNinthEntry
