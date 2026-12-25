def possible (r m N : Nat) :=
  let G := iterate line r (chain N)
  ∃ f : G.V → Fin m, ∀ x y, G.edge x y → f x ≠ f y
def limit (r m) := peak (possible r m)
def width (n) := limit n (Queue.wait n)
def seventyThirdEntry := Shifts.width seventySecondEntry
