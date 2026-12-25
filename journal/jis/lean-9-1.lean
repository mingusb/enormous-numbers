def Computes (n : Nat) (b : Box) (f : Tape → Bool) :=
  ∃ s, Eval b.p b.e n 0 0 s ∧ ∀ x, Walk b x 0 s (f x)
def Score (n : Nat) (b : Box) (k : Nat) :=
  Size n b ∧ ∃ f, Computes n b f ∧ Optimal f k
def best (n : Nat) := peak (fun k => ∃ b, Score n b k)
def ninthEntry := Scan.best eighthEntry
