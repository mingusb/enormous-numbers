def Realizes (f : Tape → Bool) (d : Nat) :=
  ∃ p, Poly d p ∧ ∀ x, sign (f x) (p x)
def Score (n : Nat) (b : Box) (d : Nat) :=
  Size n b ∧ ∃ f, Computes n b f ∧ Realizes f d ∧ ∀ e, Realizes f e → d ≤ e
def run (n : Nat) := peak (fun d => ∃ b, Score n b d)
def thirtySixthEntry := Threshold.run thirtyFifthEntry
