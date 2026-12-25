inductive Cell where
  | blank | base | fuel | sweep
  | idle (k : Nat)
  | head (k : Nat)
  deriving DecidableEq
def tick (R : Rule) (w : Tape) : Tape :=
  fun z => R (w (z-1),w z,w (z+1))
def Move (R : Rule) (u v : Tape) :=
  u ≠ dead ∧ tick R u = v
