def bound (n k : Nat) (p : Partition) := n + p.cut 1 + k
def Found (n k N : Nat) (C : Paint) :=
  ∃ p : Partition, p.cut (bound n k p) < N ∧
    ∃ c, ∀ q : Partition, q.cut k ≤ bound n k p → C ((q.comp p).pre k) = c
def run (n k d : Nat) := peak (Counter n k d)
def thirtyThirdEntry := Dual.run thirtySecondEntry thirtySecondEntry thirtySecondEntry
