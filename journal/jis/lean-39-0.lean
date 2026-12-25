def mark : Nat → Nat
  | 0 => 1
  | i+1 => Vectors.finish (i+1) ((i+2)*mark i)
def ways : Nat → Rate
  | 0 => fun k => if k = 0 then 1 else 0
  | d+1 => fun k => ((List.range (k+1)).map fun i =>
      if mark i ≤ k then ways d (k-mark i) else 0).sum
abbrev Term := Nat × Nat
def part (m : Term) (k : Nat) :=
  if m.1 ≤ k then ways m.2 (k-m.1) else 0
