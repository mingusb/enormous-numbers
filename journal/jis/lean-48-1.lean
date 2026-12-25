def Shows {X} (n k : Nat) (L : List X) (G : Links X) :=
  ∀ C, Valid n C → ∃ f, Increases f ∧ f (demand n 2 f - 1) < k ∧
    ∃ c, ∀ H : Shape, ∃ v : Nat → X, (∀ i, v i ∈ L) ∧
      ∀ a b, a < b → b < demand n 2 f →
        (G (f a) (f b) (v a) (v b) ↔ H a b) ∧
        (H a b → C (f a) (f b) (v a) (v b) = c)
