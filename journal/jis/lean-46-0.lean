abbrev Log := Int → Nat
def add (u : Log) (i : Int) : Log := fun j => if j = i then u j + 1 else u j
def hot (m : Nat) (u : Log) (i : Int) :=
  2*u i + 2 ≤ (if i = 0 then 2*m else 0) + u (i-1) + u (i+1)
def quiet (m : Nat) (u : Log) := ∀ i, ¬hot m u i
abbrev Move := Int → Nat → Nat → Prop
