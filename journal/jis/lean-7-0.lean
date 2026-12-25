def demand (n r : Nat) (f : Rate) := n + f 0 + r
def Large (n r N : Nat) (C : Paint) :=
  ∃ f, Increases f ∧ f (demand n r f - 1) < N ∧
    ∃ c, ∀ g, Increases g → g (r-1) < demand n r f → C (chunk r (f ∘ g)) = c
