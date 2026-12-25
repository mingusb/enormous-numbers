def Print : Nat → Type 5
  | 0 => Pair → Prop
  | h+1 => Print h → Prop
def impression (m : Nat) (a : Table) : (h : Nat) → Print h
  | 0 => matrix m a
  | h+1 => fun t => ∃ r, impression (m+1) (extend a r) h = t
def layers := (List.range columns.length).foldl (fun x i => x*(i+1)) 1
def pattern : Pattern :=
  fun i j => impression 1 (fun _ => origin i) layers = impression 1 (fun _ => origin j) layers
def palette := chromatic pattern

noncomputable def ninetySixthEntry := Distances.palette
