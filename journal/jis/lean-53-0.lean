def plus (a b : Vec d) : Vec d := fun i => a i + b i
def empty : Vec d := fun _ => 0
def sumOf : List (Vec d) → Vec d
  | [] => empty
  | x::l => plus x (sumOf l)
def back (k) (a : Vec d) := ∀ i, 2^k ∣ a i
def free (k) (l : List (Vec d)) :=
  ∀ s : List (Vec d), s.Sublist l → s ≠ [] → ¬back k (sumOf s)
