def Budget (n x : Nat) (P : Program) :=
  Small n x ∧ P.length ≤ slots n ∧ ∀ q ∈ P, Small n q.1 ∧ Small n q.2
def Length (n k : Nat) := ∃ x P, Budget n x P ∧ Halt P x k
def run (n : Nat) := peak (Length n)
def twentyNinthEntry := Ratio.run twentyEighthEntry
