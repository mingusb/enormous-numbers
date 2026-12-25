def Witness (p q : Perm) (f : Rate) :=
  (∀ i, i < width p → f i < width q) ∧
    ∀ i j, i < j → j < width p →
      f i < f j ∧ inv p i j = inv q (f i) (f j)
def Pattern (p q : Perm) := ∃ f, Witness p q f
def run (n : Nat) := record Pattern (fun i => Small (n+i))
def twentySixthEntry := Orders.run twentyFifthEntry
