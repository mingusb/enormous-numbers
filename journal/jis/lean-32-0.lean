def plug (a : Nat) (w : Word) (i : Nat) := w.map (put a i)
def level (a : Nat) (w : Word) (v : Nat → Word) (f : Rate) : Nat → Word
  | 0 => w
  | j+1 => level a w v f j ++ plug a (v j) (f j)
def Tree (a : Nat) (w : Word) (v : Nat → Word) :=
  Good a w ∧ ∀ i, starts a (v i)
