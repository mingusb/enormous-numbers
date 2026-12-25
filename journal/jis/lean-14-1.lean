def First (n : Nat) (G : Game) (k : Nat) :=
  Small n G ∧ Clears G k ∧ ∀ m, Clears G m → k ≤ m
def longest (n : Nat) := peak (fun k => ∃ G, First n G k)
def fourteenthEntry := Duet.longest thirteenthEntry
