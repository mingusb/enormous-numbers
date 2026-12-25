def Bad (n : Nat) (l : List Tape) :=
  ∃ f g, Allowed n f ∧ Allowed n g ∧ f ≠ g ∧ ∀ x ∈ l, f x = g x
def Enough (n t : Nat) :=
  let D := inputs (horizon n)
  2 * mass D t (Bad n) ≤ D.length ^ t
