def safe (O n k) :=
  n ≤ k ∧ ∀ b, Size n b → reliable (Signals.lamp O n b) n k
def deadline (O n) := minimum (safe O n)
def table : Nat → Rate
  | 0 => id
  | j+1 => deadline (table j)
def wait (n : Nat) := table (n+1) n
def seventySecondEntry := Queue.wait seventyFirstEntry
