def top (x : List Pair) := x.flatMap Prod.fst
def bot (x : List Pair) := x.flatMap Prod.snd
def Legal (D x : List Pair) := ∀ p ∈ x, p ∈ D
def Match (D : List Pair) (k : Nat) :=
  ∃ x, Legal D x ∧ x.length = k ∧ x ≠ [] ∧ top x = bot x
