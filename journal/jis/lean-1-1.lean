def prefixSum (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum d n + if fresh d n then 2^n else 0
def limit (d : Nat) := choose (completion (finiteColors d 1) (shade d))
def mask (d : Nat) := prefixSum d (limit d)
def entry : Nat := mask (2^512)
