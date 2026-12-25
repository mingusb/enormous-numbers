def bit (f : Rate) (i : Nat) :=
  if Solves f (decode i) i 0 then 1 else 0
def seen (f : Rate) (t i : Nat) :=
  ∃ j, j ≤ t ∧ Time f (decode i) [i] [0] j
def guess (f t i) := if seen f t i then 1 else 0
def stable (f n k) :=
  ∀ p, depth p ≤ 2*n → ∀ t, k ≤ t → guess f t (code p) = bit f (code p)
def settle (f n) := minimum (stable f n)
