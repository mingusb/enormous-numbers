structure Flip {A} (G : Group A) where
  act : A → A
  invol : ∀ a, act (act a) = a
  linear : ∀ a b, act (G.plus a b) = G.plus (act a) (act b)
def commute {A} {G : Group A} (X Z : Flip G) :=
  ∀ a, X.act (Z.act a) = Z.act (X.act a)
structure System {A} (G : Group A) (d : Nat) where
  x : Fin d → Flip G
  z : Fin d → Flip G
  cross : ∀ i a, (z i).act ((x i).act a) = G.neg ((x i).act ((z i).act a))
  xx : ∀ i j, commute (x i) (x j)
  zz : ∀ i j, commute (z i) (z j)
  zx : ∀ i j, i ≠ j → commute (z i) (x j)
