structure Base (D : Type) where
  z : D
  S : D → D → Prop
  add : D → D → D → Prop
  mul : D → D → D → Prop
def Fixed {D : Type} (b : Base D) (p : Expr) (R : Facts D) :=
  ∀ x y z v, R x y z v ↔ Holds b R p x y z v
