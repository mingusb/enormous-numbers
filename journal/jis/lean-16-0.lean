def Lasts (n k : Nat) :=
  ∃ f y, size f ≤ n ∧ Typed f (nat ⇒ₜ nat) ∧
    Rewrite.Path Forward k (f ⬝ numeral n) y
def run (n : Nat) := peak (Lasts n)
def sixteenthEntry := Calculus.run fifteenthEntry
