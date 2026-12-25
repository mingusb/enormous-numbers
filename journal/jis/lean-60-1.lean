def total (x : Rate) : Rate
  | 0 => x 1
  | j+1 => total x j + x (j+2)
def fires (n : Nat) (b : Box) (x : Rate) :=
  ∃ m, Eval b.p b.e n 0 0 m ∧ ∃ j, Eval b.q b.d m (total x j) (x 0) 0
def steady (n : Nat) (x : Rate) :=
  Increases x ∧ ∀ b, Size n b → same (fires n b) x
def start (n) := minimum (fun k => ∃ x, steady n x ∧ x n = k)
def sixtiethEntry := Beacons.start fiftyNinthEntry
