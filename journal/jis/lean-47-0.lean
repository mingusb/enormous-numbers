def pair : Nat → Nat × Nat
  | 0 => (0,1)
  | t+1 => ((pair t).2, (pair t).1 + (pair t).2)
def invisible (n d : Nat) :=
  ∀ f, Allowed n f → ∀ x : Nat, f (x+d).testBit = f x.testBit
