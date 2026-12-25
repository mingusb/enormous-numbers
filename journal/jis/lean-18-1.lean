def Large (a n r N : Nat) (C : Paint) :=
  ∃ f, Tower a f ∧ depths f (demand n r (depths f)-1) < N ∧
    ∃ c, ∀ g z, Increases g → g (r-1) < demand n r (depths f) →
      Select a r f g z → C (chunk r z) = c
def run (a n r d : Nat) := peak (Counter a n r d)
def eighteenthEntry := Alphabet.run seventeenthEntry seventeenthEntry seventeenthEntry seventeenthEntry
