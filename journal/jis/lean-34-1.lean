def image {k m L} (B : Basis k m) (A : Basis m L) :=
  chunk L (applyBits B.col m ∘ A.col)
def Found (n k N : Nat) (C : Paint) :=
  ∃ m L, ∃ A : Basis m L, L < N ∧ m = n + A.pos 0 + k ∧
    ∃ c, ∀ B : Basis k m, C (image B A) = c
def run (n k d : Nat) := peak (Counter n k d)
def thirtyFourthEntry := Binary.run thirtyThirdEntry thirtyThirdEntry thirtyThirdEntry
