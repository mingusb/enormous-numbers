def Output (n : Nat) (w : Tape) (r : Nat) :=
  ∃ s v, packet s ++ v = w ∧ Result s n r
def Tail (n b : Nat) (w : Tape) := ∃ r, b ≤ r ∧ Output n w r
def digits := List.range 16
def Safe (n b : Nat) :=
  ∀ t, 2^(n^2) * Lot.mass digits t (Tail n b) ≤ 16^t
def quantile (n : Nat) := minimum (Safe n)
def thirtyFifthEntry := Pipeline.quantile thirtyFourthEntry
