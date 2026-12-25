def Level : Nat → Type
  | 0 => Rate
  | k+1 => Level k → Level k
def church (k a : Nat) : Level (k+2) :=
  fun (f : Level k → Level k) => repeatOp f a
def descendTypes (a : Nat) : (k : Nat) → Level (k+2) → Level 2
  | 0,x => x
  | k+1,x => descendTypes a k (x (church k a))
