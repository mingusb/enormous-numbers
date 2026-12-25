abbrev Family := List Bool → Prop
def cut (b : Bool) (S : Family) : Family := fun w => S (b::w)
def both (S : Family) : Family := fun w => cut false S w ∧ cut true S w
def vol : Nat → Family → Nat
  | 0,S => if S [] then 1 else 0
  | d+1,S => vol d (cut false S) + vol d (cut true S)
def edges : Nat → Family → Nat
  | 0,_ => 0
  | d+1,S => edges d (cut false S) + edges d (cut true S) + 2*vol d (both S)
