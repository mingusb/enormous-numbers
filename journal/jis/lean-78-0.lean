def answers (f : Rate) (n : Nat) (p : Cmd) (i : Nat) :=
  ∃ v, Run f p [n,i] [v] ∧ 0 < v
def testable (f : Rate) (n : Nat) (p : Cmd) :=
  depth p ≤ 2*n ∧ ∀ i, ∃ v, Run f p [n,i] [v]
