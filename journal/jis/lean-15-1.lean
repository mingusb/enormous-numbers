def seq (b x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => change (b+i) (b+i+1) (seq b x i) - 1
def duration (b x : Nat) := minimum (fun i => seq b x i = 0)
def run (n : Nat) := duration n (n^(n^n))
def fifteenthEntry := Radix.run fourteenthEntry
