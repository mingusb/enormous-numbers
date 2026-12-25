def survives (m k) := ∃ S, vol (m+m) S = k ∧ 0 < k ∧ m*k ≤ edges (m+m) S
def needed (m) := minimum (survives m)
def cost (n) := needed (Beacons.start n)
def sixtyFourthEntry := Boundary.cost sixtyThirdEntry
def estimate (v e : Nat) := v = 0 ∧ e = 0 ∨ ∃ r : Nat, e + 2^r ≤ (r+1)*v

def locked : Nat → Family
  | 0,_ => True
  | _+1,[] => False
  | d+1,b::w => b = false ∧ locked d w
