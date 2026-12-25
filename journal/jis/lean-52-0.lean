abbrev Rel (X : Type) := X → X → Prop
def tag {X} (R : Rel X) : Rel (Bool × X) :=
  fun a b => a.1 = b.1 ∧ R a.2 b.2
def answer {X} (u : Bool) (R : Rel X) : Rel (List X) :=
  if u then fun a b => ∀ y ∈ b, ∃ x ∈ a, R x y
  else fun a b => ∀ x ∈ a, ∃ y ∈ b, R x y
def Plan : Nat → Type
  | 0 => Nat
  | d+1 => List (Bool × Plan d)
