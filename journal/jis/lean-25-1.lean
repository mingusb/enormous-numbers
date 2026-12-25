def Mixed (S : List Kernel) (k : Nat) :=
  ∃ ks : List Kernel, ks.length = k ∧ (∀ K ∈ ks, K ∈ S) ∧ ∀ v, flat (evolve ks v)
def size (n : Nat) := peak (fun k => ∃ S, First n S k)
def twentyFifthEntry := Mix.size twentyFourthEntry
