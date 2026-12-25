def Mortal (S : List Matrix) (k : Nat) :=
  ∃ ms : List Matrix, ms.length = k ∧ (∀ m ∈ ms, m ∈ S) ∧
    ∀ v, applyAll ms v = (0,0,0)
def size (n : Nat) := peak (fun k => ∃ S, First n S k)
def twentyFourthEntry := Vanish.size twentyThirdEntry
