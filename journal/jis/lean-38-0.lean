def start : Nat → Nat
  | 0 => 0
  | r+1 => start r + Cells.ack (2*(r+4)) (r+4)
def phase (i : Nat) := peak (fun r => start r ≤ i)
def den : Nat → Nat
  | 0 => 16
  | i+1 => den i ^ (phase i + 3)
def stride (i : Nat) := den i ^ (phase i + 2)
def num : Nat → Nat
  | 0 => 1
  | i+1 => num i * stride i + 1
