abbrev Bits := List Bool
abbrev Rel := Bits → Bits → Prop
def answer (R : Rel) (x y : Bits) :=
  ∀ l a r, x = l ++ a::r →
    ∃ u v, y = u ++ a::v ∧ R l u ∧ R r v
def same : Nat → Rel
  | 0 => fun _ _ => True
  | k+1 => fun x y => answer (same k) x y ∧ answer (same k) y x
