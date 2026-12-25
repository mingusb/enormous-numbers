def First (n : Nat) (D : List Pair) (k : Nat) :=
  Budget n D ∧ Match D k ∧ ∀ m, Match D m → k ≤ m
def size (n : Nat) := peak (fun k => ∃ D, First n D k)
def twentyThirdEntry := MatchBox.size twentySecondEntry
