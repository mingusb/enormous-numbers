abbrev Vec (d : Nat) := Fin d → Nat
def Fits {d} (a b : Vec d) := ∀ i, a i ≤ b i
def Box {d} (n : Nat) (a : Vec d) := ∀ i, a i ≤ n
