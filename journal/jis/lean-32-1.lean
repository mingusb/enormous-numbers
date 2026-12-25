def Found (n N : Nat) (C : Paint) :=
  ∃ w v, Tree n w v ∧ n ≤ w.length ∧
    depth w v (Front.length n (depth w v)) < N ∧
    ∃ c, ∀ j, j ≤ Front.length n (depth w v) → ∀ f : Rate,
      (∀ i, i < j → f i < n) → C (level n w v f j) = c
def Counter (n N : Nat) := ∃ C, (∀ w, C w < n) ∧ ¬Found n N C
def run (n : Nat) := peak (Counter n)
def thirtySecondEntry := Grove.run thirtyFirstEntry
