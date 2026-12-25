def Chain (d n k : Nat) (f : Nat → Poly d) :=
  ∀ i, i < k → Small (n+i) (f i) ∧ ¬Span (Past f i) (f i)
def run (d n : Nat) := peak (fun k => ∃ f, Chain d n k f)
def twentiethEntry := Ideals.run nineteenthEntry nineteenthEntry
