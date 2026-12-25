inductive Term
  | zero
  | node (exponent rest : Term)
def val (b : Nat) : Term → Nat
  | zero => 0
  | node e t => b ^ val b e + val b t
def change (b c x : Nat) := val c (notationAt b x)
