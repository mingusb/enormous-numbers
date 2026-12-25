def Output (n v : Nat) :=
  ∃ p e, cost p + cost e ≤ n ∧ Eval p e n 0 0 v
def best (n : Nat) := peak (Output n)
def eighthEntry := Machine.best seventhEntry
