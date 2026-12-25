structure Frame (k s : Nat) where
  u : Pt
  v : Pt
  X : Nat → Pt
  Y : Nat → Pt
  basis : det u v ≠ 0
  start : diff (X 0) u = u
  fit : near s u ∧ near s v ∧ ∀ i, i ≤ k → near s (X i) ∧ near s (Y i)
