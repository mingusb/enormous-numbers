import Init

/-! Two raw datatypes. The first stores tagged values and pairs.
The second is a labelled tree with four possible arities. No functions,
interpretation of nodes, reactions, algorithms or numbers are defined here.
The namespace keeps the original kernel names of the constructors. -/

namespace Fusion

inductive Dot where
  | blank
  | space (A : Type 8)
  | point {A : Type 8} (a : A)
  | pair (x y : Dot)

inductive Shape (A B C D : Type 8) where
  | atom (x : A)
  | pendant (y : B) (s : Shape A B C D)
  | bridge (z : C) (s t : Shape A B C D)
  | spray (w : D) (parts : Nat → Shape A B C D)

end Fusion
