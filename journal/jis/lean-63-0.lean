abbrev Map := Tape → Tape
def ones (x : Tape) : Rate
  | 0 => 0
  | i+1 => ones x i + (x i).toNat
def move (n : Nat) (b : Box) : Map := fun x i =>
  if ∃ m, Eval b.p b.e n 0 0 m ∧ Eval b.q b.d m (i+1) (ones x i) 0
  then !x i else x i
def fixes (f : Map) (k : Nat) := ∀ x, repeatOp f k x = x
