def Large (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ cost f (demand n r f) ≤ N ∧
    ∃ c, ∀ w, Packet f (demand n r f) 0 w → w.length = r → C w = c
def Counter (n r d N : Nat) := ∃ C, (∀ w, C w < d) ∧ ¬Large n r N C
def run (n r d : Nat) := peak (Counter n r d)
def thirteenthEntry := Blocks.run twelfthEntry twelfthEntry twelfthEntry
