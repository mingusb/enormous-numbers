abbrev Test := Nat → Bool
abbrev Panel := List Test
def distance (L : Panel) (x y : Nat) := tally L (fun f => f x ≠ f y)
def same (n x y : Nat) :=
  ∀ f, Allowed n f → ∀ z : Nat, f (z+x).testBit = f (z+y).testBit
def reliable (n : Nat) (L : Panel) :=
  ∀ x y, 2*distance L x y ≤ L.length → same n x y
