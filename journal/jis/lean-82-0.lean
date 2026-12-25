def ways (a b r t : Nat) :=
  ∃ X : Rate, (∀ i, i ≤ r → ∃ y, a*X i + b*y = t) ∧
    ∀ i j, i ≤ r → j ≤ r → X i = X j → i=j
def request (f n a b r) :=
  2 ≤ a ∧ 2 ≤ b ∧ Nat.Coprime a b ∧
  Spectrum f n a ∧ Spectrum f n b ∧ Spectrum f n r
