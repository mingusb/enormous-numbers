def flat (v : Mass) := v.2.1 = v.1 ∧ v.2.2.1 = v.1 ∧ v.2.2.2 = v.1
def evolve (ks : List Kernel) (v : Mass) := ks.foldr step v
def near (r : Nat) (x : Int) := (x-4*(r : Int)).natAbs ≤ r
def Fair (r : Nat) (K : Kernel) :=
  Each (Each (near r)) K ∧
  Each (fun row => total row = 16*(r : Int)) K ∧
  ∀ v, total (step K v) = 16*(r : Int)*total v
