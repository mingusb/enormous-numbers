def Counter (n r d N : Nat) :=
  ∃ C, (∀ l, C l < d) ∧ ¬ Large n r N C
def run (n r d : Nat) := peak (Counter n r d)
def seventhEntry := Ramsey.run sixthEntry sixthEntry sixthEntry
