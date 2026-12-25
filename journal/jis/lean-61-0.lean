abbrev Weights := Nat → Int
def point (j : Nat) := ((2^j : Nat) : Int)
def moment (f : Weights) (j : Nat) : Nat → Int
  | 0 => 0
  | m+1 => moment f j m + f m * (point m)^j
def faces (f : Weights) : Nat → Nat
  | 0 => 0
  | m+1 => faces f m + (f m).natAbs
def equal (d : Nat) (f : Weights) :=
  ∀ j, j ≤ d → moment f j (d+2) = 0
