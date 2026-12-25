def gap (m a b c d : Nat) :=
  0 < b ∧ b ≤ m ∧ 0 < d ∧ d ≤ m ∧ a*d < b*c
def fits (a b c d u v : Nat) := 0 < v ∧ a*v < b*u ∧ d*u < c*v
def coversAll (m k : Nat) :=
  ∀ a b c d, gap m a b c d → ∃ u v, v ≤ k ∧ fits a b c d u v
def enough (f n k) := ∀ m, Spectrum f n m → coversAll m k
def price (f n) := minimum (enough f n)
