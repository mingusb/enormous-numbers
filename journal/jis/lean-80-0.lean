inductive Move : List Nat → List Nat → Prop where
  | first {x y : Nat} {l} : y < x → Move (x::l) (y::l)
  | rest {x a b} : Move a b → Move (x::a) (x::b)
def loses (l : List Nat) : Prop := ∀ b, (h : Move l b) → ¬ loses b
termination_by l.sum
decreasing_by exact drops h
