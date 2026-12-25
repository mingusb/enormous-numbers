  axis : ∀ i, i ≤ k → det (X i) u = 0 ∧ det (Y i) v = 0
  copy : ∀ i, i ≤ k → det (diff (Y i) (X i)) (diff v u) = 0
  cross : ∀ i, i < k → det (diff (X (i+1)) (Y i)) (diff (X i) v) = 0
def radius (k) := minimum (fun s => Nonempty (Frame k s))
def grid (n) := radius (Shifts.width n)
def seventyFourthEntry := Lattice.grid seventyThirdEntry
